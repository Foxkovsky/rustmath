//! Sign-rationalization parser for reducible-base logarithmic sums and rational factors.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::rational::{RationalForm, extract_rational};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    const_base_primes, eval_const_rat, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::poly_extract::num_error;

pub(super) const MAX_DEG: usize = 10;
type PrimeVec = BTreeMap<i64, Rat>;

pub(super) struct FactorSign {
    pub(super) sign_poly: UniPoly,
    pub(super) pos_polys: Vec<UniPoly>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) guards: Vec<Constraint>,
}

const MAX_DEPTH: usize = 64;

pub(super) fn has_var_log(expr: &Expr, var: &SymbolId) -> bool {
    has_var_log_depth(expr, var, 0)
}

fn has_var_log_depth(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match expr {
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Ln, args) => {
            args.iter().any(|a| a.free_symbols().contains(var))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().any(|x| has_var_log_depth(x, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            has_var_log_depth(b, var, depth + 1) || has_var_log_depth(e, var, depth + 1)
        }
        Expr::Rel(_, a, b) => {
            has_var_log_depth(a, var, depth + 1) || has_var_log_depth(b, var, depth + 1)
        }
        _ => false,
    }
}

pub(super) fn rationalize_factor(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<FactorSign>, Unsupported> {
    if !has_var_log(expr, var) {
        let Some(rf) = extract_rational(expr, var)? else {
            return Ok(None);
        };
        let sign_poly = rf.numer.checked_mul(&rf.denom)?;
        let (mut neq_polys, mut guards) = (Vec::new(), Vec::new());
        if rf.denom.degree().unwrap_or(0) > 0 {
            neq_polys.push(rf.denom.clone());
            guards.push(Constraint::non_zero(rf.denom.to_expr(var)));
        }
        return Ok(Some(FactorSign {
            sign_poly,
            pos_polys: Vec::new(),
            neq_polys,
            guards,
        }));
    }
    rationalize_log_sum(expr, var)
}

struct LogTerm {
    coeff: Rat,
    arg: Expr,
    base: Expr,
}

fn flatten_log_terms(
    expr: &Expr,
    scale: &Rat,
    const_sum: &mut Rat,
    logs: &mut Vec<LogTerm>,
    depth: usize,
) -> Option<()> {
    if depth > MAX_DEPTH {
        return None;
    }
    if let Some(r) = eval_const_rat(expr) {
        *const_sum = const_sum.checked_add(&scale.checked_mul(&r).ok()?).ok()?;
        return Some(());
    }
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|x| flatten_log_terms(x, scale, const_sum, logs, depth + 1)),
        Expr::Mul(xs) => {
            let (mut s, mut rest) = (scale.clone(), Vec::new());
            for x in xs {
                if let Some(r) = eval_const_rat(x) {
                    s = s.checked_mul(&r).ok()?;
                } else {
                    rest.push(x);
                }
            }
            if rest.is_empty() {
                *const_sum = const_sum.checked_add(&s).ok()?;
                return Some(());
            }
            let [single] = rest.as_slice() else {
                return None;
            };
            flatten_log_terms(single, &s, const_sum, logs, depth + 1)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            logs.push(LogTerm {
                coeff: scale.clone(),
                arg: args[0].clone(),
                base: args[1].clone(),
            });
            Some(())
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            logs.push(LogTerm {
                coeff: scale.clone(),
                arg: args[0].clone(),
                base: Expr::int(10),
            });
            Some(())
        }
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            logs.push(LogTerm {
                coeff: scale.clone(),
                arg: args[0].clone(),
                base: Expr::constant(MathConst::E),
            });
            Some(())
        }
        _ => None,
    }
}

fn unit_base_gt_one(base: &Expr) -> Option<PrimeVec> {
    let pv = const_base_primes(base)?;
    if pv.is_empty() {
        return None;
    }
    let mut lcm_den = 1i64;
    for r in pv.values() {
        lcm_den = lcm_i64(lcm_den, r.denom().to_i64()?)?;
    }
    let (mut ints, mut g) = (Vec::with_capacity(pv.len()), 0i64);
    for (&p, r) in &pv {
        let v = r
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()?
            .numer()
            .to_i64()?;
        g = gcd_i64(g, v.abs());
        ints.push((p, v));
    }
    if g <= 0 {
        return None;
    }
    let (mut unit, mut log_val) = (BTreeMap::new(), 0.0f64);
    for (p, v) in ints {
        let e = v / g;
        log_val += (e as f64) * (p as f64).ln();
        unit.insert(p, Rat::from_i64(e));
    }
    if log_val.abs() < 1e-12 {
        return None;
    }
    if log_val < 0.0 {
        unit = scale_vec(&unit, &Rat::from_i64(-1))?;
    }
    Some(unit)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a.abs(), b.abs());
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

fn unwrap_sqrt_arg(expr: &Expr) -> (Expr, Rat) {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
        && let Ok(half) = Rat::new(Int::one(), Int::from_i64(2))
    {
        return (args[0].clone(), half);
    }
    (expr.clone(), Rat::one())
}

pub(super) fn rationalize_log_sum(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<FactorSign>, Unsupported> {
    let (mut const_sum, mut logs) = (Rat::zero(), Vec::new());
    if flatten_log_terms(expr, &Rat::one(), &mut const_sum, &mut logs, 0).is_none()
        || logs.is_empty()
    {
        return Ok(None);
    }
    if logs
        .iter()
        .all(|lt| lt.base == Expr::constant(MathConst::E))
    {
        if !const_sum.is_zero() {
            return Ok(None);
        }
        return rationalize_natural_log_sum(&logs, var);
    }
    let Some(unit) = unit_base_gt_one(&logs[0].base) else {
        return Ok(None);
    };
    let (mut weights, mut lcm_den, mut guards) = (Vec::with_capacity(logs.len()), 1i64, Vec::new());
    for lt in &logs {
        let Some(r_b) = const_base_primes(&lt.base).and_then(|bp| vec_ratio(&bp, &unit)) else {
            return Ok(None);
        };
        if r_b.is_zero() {
            return Ok(None);
        }
        let (inner, mult) = unwrap_sqrt_arg(&lt.arg);
        if lt.arg.free_symbols().contains(var) {
            push_unique(&mut guards, Constraint::positive(lt.arg.clone()));
            if inner != lt.arg {
                push_unique(&mut guards, Constraint::non_negative(inner.clone()));
            }
        }
        let w = lt
            .coeff
            .checked_mul(&mult)
            .map_err(num_error)?
            .checked_div(&r_b)
            .map_err(num_error)?;
        let Some(den) = w.denom().to_i64().and_then(|d| lcm_i64(lcm_den, d)) else {
            return Ok(None);
        };
        lcm_den = den;
        weights.push((w, inner));
    }
    let scaled_const = const_sum
        .neg_val()
        .checked_mul(&Rat::from_i64(lcm_den))
        .map_err(num_error)?;
    let Some(rhs_const) = scale_vec(&unit, &scaled_const).and_then(|v| vec_to_const_rat(&v)) else {
        return Ok(None);
    };
    build_product_sign(&weights, lcm_den, &rhs_const, guards, var)
}

fn rationalize_natural_log_sum(
    logs: &[LogTerm],
    var: &SymbolId,
) -> Result<Option<FactorSign>, Unsupported> {
    let (mut weights, mut lcm_den, mut guards) = (Vec::with_capacity(logs.len()), 1i64, Vec::new());
    for lt in logs {
        let (inner, mult) = unwrap_sqrt_arg(&lt.arg);
        if lt.arg.free_symbols().contains(var) {
            push_unique(&mut guards, Constraint::positive(lt.arg.clone()));
            if inner != lt.arg {
                push_unique(&mut guards, Constraint::non_negative(inner.clone()));
            }
        }
        let w = lt.coeff.checked_mul(&mult).map_err(num_error)?;
        let Some(den) = w.denom().to_i64().and_then(|d| lcm_i64(lcm_den, d)) else {
            return Ok(None);
        };
        lcm_den = den;
        weights.push((w, inner));
    }
    build_product_sign(&weights, lcm_den, &Rat::one(), guards, var)
}

fn build_product_sign(
    weights: &[(Rat, Expr)],
    lcm_den: i64,
    rhs_const: &Rat,
    mut guards: Vec<Constraint>,
    var: &SymbolId,
) -> Result<Option<FactorSign>, Unsupported> {
    let one = UniPoly::from_coeffs(vec![Rat::one()])?;
    let (mut pos_p, mut neg_p, mut neg_sign) = (
        one.clone(),
        UniPoly::from_coeffs(vec![rhs_const.clone()])?,
        one,
    );
    let (mut pos_polys, mut neq_polys) = (Vec::new(), Vec::new());
    for (w, arg) in weights {
        let Some(n) = w
            .checked_mul(&Rat::from_i64(lcm_den))
            .ok()
            .and_then(|r| r.numer().to_i64())
        else {
            return Ok(None);
        };
        if n == 0 || n.abs() > 4 {
            return Ok(None);
        }
        let Some(rf) = extract_rational(&canon(arg)?, var)? else {
            return Ok(None);
        };
        if !add_domain_from_rf(&rf, arg, var, &mut pos_polys, &mut neq_polys, &mut guards)? {
            return Ok(None);
        }
        let mag = usize::try_from(n.unsigned_abs()).map_err(|_| Unsupported::OutOfScope("exp"))?;
        let (pn, pd) = (poly_pow(&rf.numer, mag)?, poly_pow(&rf.denom, mag)?);
        let Some(next_sign) =
            apply_odd_sign(neg_sign, if n > 0 { &rf.denom } else { &rf.numer }, mag)?
        else {
            return Ok(None);
        };
        neg_sign = next_sign;
        if n > 0 {
            pos_p = pos_p.checked_mul(&pn)?;
            neg_p = neg_p.checked_mul(&pd)?;
        } else {
            neg_p = neg_p.checked_mul(&pn)?;
            pos_p = pos_p.checked_mul(&pd)?;
        }
        if pos_p.degree().unwrap_or(0) > MAX_DEG || neg_p.degree().unwrap_or(0) > MAX_DEG {
            return Ok(None);
        }
    }
    let sign_poly = pos_p.checked_sub(&neg_p)?.checked_mul(&neg_sign)?;
    if sign_poly.degree().unwrap_or(0) > MAX_DEG {
        return Ok(None);
    }
    Ok(Some(FactorSign {
        sign_poly,
        pos_polys,
        neq_polys,
        guards,
    }))
}

fn add_domain_from_rf(
    rf: &RationalForm,
    arg: &Expr,
    var: &SymbolId,
    pos_polys: &mut Vec<UniPoly>,
    neq_polys: &mut Vec<UniPoly>,
    guards: &mut Vec<Constraint>,
) -> Result<bool, Unsupported> {
    if arg.free_symbols().contains(var) {
        pos_polys.push(rf.numer.checked_mul(&rf.denom)?);
    } else {
        let ok = rf.numer.degree().unwrap_or(0) == 0
            && rf.denom.degree().unwrap_or(0) == 0
            && rf
                .numer
                .coeff(0)
                .checked_mul(&rf.denom.coeff(0))
                .is_ok_and(|prod| prod.is_positive());
        if !ok {
            return Ok(false);
        }
    }
    if rf.denom.degree().unwrap_or(0) > 0 {
        neq_polys.push(rf.denom.clone());
        push_unique(guards, Constraint::non_zero(rf.denom.to_expr(var)));
    }
    Ok(true)
}

fn apply_odd_sign(
    neg_sign: UniPoly,
    poly: &UniPoly,
    mag: usize,
) -> Result<Option<UniPoly>, Unsupported> {
    if mag.is_multiple_of(2) {
        return Ok(Some(neg_sign));
    }
    if poly.is_zero() {
        return Ok(None);
    }
    if poly.degree().unwrap_or(0) > 0 {
        Ok(Some(neg_sign.checked_mul(poly)?))
    } else if poly.coeff(0).is_negative() {
        Ok(Some(neg_sign.checked_scale(&Rat::from_i64(-1))?))
    } else {
        Ok(Some(neg_sign))
    }
}

fn poly_pow(p: &UniPoly, k: usize) -> Result<UniPoly, Unsupported> {
    let mut acc = UniPoly::from_coeffs(vec![Rat::one()])?;
    for _ in 0..k {
        acc = acc.checked_mul(p)?;
    }
    Ok(acc)
}

pub(super) fn push_unique<T: PartialEq>(vec: &mut Vec<T>, item: T) {
    if !vec.contains(&item) {
        vec.push(item);
    }
}
