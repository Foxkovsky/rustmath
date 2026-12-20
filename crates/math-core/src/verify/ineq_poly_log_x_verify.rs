//! Independent TCB verification for `P(log_B(x)) op 0` exponential/power-log inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Bound, Condition, Endpoint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{const_base_primes, eval_const_exp_rat, rat_prime_vec, vec_ratio};
use super::ineq_varbase_verify::assemble_intervals;
use super::interval_scan::{cell_samples, roots_of, sorted_critical};
use super::sturm;

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

fn holds_op(op: RelOp, s: Ordering) -> bool {
    match op {
        RelOp::Lt => s == Ordering::Less,
        RelOp::Le => s != Ordering::Greater,
        RelOp::Gt => s == Ordering::Greater,
        RelOp::Ge => s != Ordering::Less,
        RelOp::Neq => s != Ordering::Equal,
        RelOp::Eq => s == Ordering::Equal,
    }
}

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

fn certified_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let rs = roots_of(poly)?;
    (sturm::real_root_count(poly) == Ok(rs.len())).then_some(rs)
}

fn find_log_x_base(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Some((arg, base)) = log_parts(expr) {
        let is_x = matches!(arg, Expr::Symbol(s) if s == var)
            || matches!(arg, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var));
        if is_x {
            let b = eval_const_exp_rat(&base, 0)?;
            if b.is_positive() && !b.is_one() {
                return Some(b);
            }
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_log_x_base(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_log_x_base(a, var).or_else(|| find_log_x_base(b, var))
        }
        _ => None,
    }
}

fn poly_in_log_x(expr: &Expr, var: &SymbolId, log_bp: &BTreeMap<i64, Rat>) -> Option<UniPoly> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return UniPoly::from_coeffs(vec![r]).ok();
    }
    if let Some((arg, base)) = log_parts(expr) {
        let base_ratio = vec_ratio(log_bp, &const_base_primes(&base)?)?;
        let arg_scale = match arg {
            Expr::Symbol(s) if s == var => Rat::one(),
            Expr::Func(FuncKind::Sqrt, a)
                if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var) =>
            {
                Rat::new(Int::one(), Int::from_i64(2)).ok()?
            }
            _ => return None,
        };
        return UniPoly::from_coeffs(vec![Rat::zero(), arg_scale.checked_mul(&base_ratio).ok()?])
            .ok();
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(UniPoly::zero(), |acc, x| {
            acc.checked_add(&poly_in_log_x(x, var, log_bp)?).ok()
        }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, x| {
                acc.checked_mul(&poly_in_log_x(x, var, log_bp)?).ok()
            }),
        Expr::Pow(b, e) => {
            let k = eval_const_exp_rat(e, 0)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| u32::try_from(v).ok())
                .filter(|&k| k <= 4)?;
            let bp = poly_in_log_x(b, var, log_bp)?;
            (0..k).try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, _| {
                acc.checked_mul(&bp).ok()
            })
        }
        _ => None,
    }
}

fn decomp_exp_poly(
    expr: &Expr,
    scale: &UniPoly,
    var: &SymbolId,
    log_bp: &BTreeMap<i64, Rat>,
    out: &mut BTreeMap<i64, UniPoly>,
) -> Option<()> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        for (p, m) in rat_prime_vec(&r)? {
            let prev = out.remove(&p).unwrap_or_else(UniPoly::zero);
            out.insert(p, prev.checked_add(&scale.checked_scale(&m).ok()?).ok()?);
        }
        return Some(());
    }
    match expr {
        Expr::Mul(xs) => xs
            .iter()
            .try_for_each(|x| decomp_exp_poly(x, scale, var, log_bp, out)),
        Expr::Pow(b, e) => {
            let next = scale.checked_mul(&poly_in_log_x(e, var, log_bp)?).ok()?;
            decomp_exp_poly(b, &next, var, log_bp, out)
        }
        _ => None,
    }
}

fn poly_ratio(a: &UniPoly, b: &UniPoly) -> Option<Rat> {
    let deg = b.degree()?;
    if a.degree() != Some(deg) {
        return None;
    }
    let ratio = a.coeff(deg).checked_div(&b.coeff(deg)).ok()?;
    (0..=deg)
        .all(|k| {
            b.coeff(k)
                .checked_mul(&ratio)
                .ok()
                .is_some_and(|v| v == a.coeff(k))
        })
        .then_some(ratio)
}

fn try_power_log_tcb(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    base_r: &Rat,
    log_bp: &BTreeMap<i64, Rat>,
) -> Option<(RelOp, UniPoly)> {
    let c = eval_const_exp_rat(rhs, 0)?;
    if !c.is_positive() {
        return None;
    }
    let (inner, root_scale) = match lhs {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            (&a[0], Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        other => (other, Rat::one()),
    };
    let Expr::Pow(b, e) = inner else { return None };
    if !matches!(b.as_ref(), Expr::Symbol(s) if s == var) {
        return None;
    }
    let ep = poly_in_log_x(e, var, log_bp)?;
    let lhs_p = UniPoly::from_coeffs(vec![Rat::zero(), root_scale])
        .ok()?
        .checked_mul(&ep)
        .ok()?;
    let log_c = vec_ratio(&rat_prime_vec(&c)?, log_bp)?;
    let diff = lhs_p
        .checked_sub(&UniPoly::from_coeffs(vec![log_c]).ok()?)
        .ok()?;
    Some((
        if *base_r > Rat::one() {
            op
        } else {
            flip_op(op)
        },
        diff,
    ))
}

fn parse_poly_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, UniPoly, Rat)> {
    let base_r = find_log_x_base(left, var).or_else(|| find_log_x_base(right, var))?;
    let log_bp = rat_prime_vec(&base_r)?;
    if let Some((eff_op, poly)) = try_power_log_tcb(op, left, right, var, &base_r, &log_bp)
        .or_else(|| try_power_log_tcb(flip_op(op), right, left, var, &base_r, &log_bp))
    {
        return Some((eff_op, poly, base_r));
    }
    let mut map = BTreeMap::new();
    let one = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
    let neg1 = UniPoly::from_coeffs(vec![Rat::from_i64(-1)]).ok()?;
    decomp_exp_poly(left, &one, var, &log_bp, &mut map)?;
    decomp_exp_poly(right, &neg1, var, &log_bp, &mut map)?;
    let nz: Vec<_> = map.into_iter().filter(|(_, p)| !p.is_zero()).collect();
    let (p0, e0) = nz.first()?.clone();
    if e0.degree().is_none_or(|d| d == 0 || d > 4) {
        return None;
    }
    let mut bval = p0 as f64;
    for (p, ep) in nz.iter().skip(1) {
        let r = poly_ratio(ep, &e0)?;
        bval *= (*p as f64).powf((r.numer().to_i64()? as f64) / (r.denom().to_i64()? as f64));
    }
    ((bval - 1.0).abs() > 1e-9).then_some((if bval > 1.0 { op } else { flip_op(op) }, e0, base_r))
}

fn map_bound_tcb(b: &Bound, base_r: &Rat, inc: bool) -> Option<Bound> {
    match b.endpoint() {
        Endpoint::NegInf => Some(if inc {
            Bound::open(Expr::int(0))
        } else {
            Bound::pos_inf()
        }),
        Endpoint::PosInf => Some(if inc {
            Bound::pos_inf()
        } else {
            Bound::open(Expr::int(0))
        }),
        Endpoint::Finite(e) => {
            let q = QuadSurd::try_from_expr(e).ok()??;
            if !q.b().is_zero() {
                return None;
            }
            let k2 = q.a().checked_mul(&Rat::from_i64(2)).ok()?;
            let ki = i32::try_from(k2.is_integer().then(|| k2.numer().to_i64()).flatten()?)
                .ok()
                .filter(|v| (-24..=24).contains(v))?;
            let val = QuadSurd::from_sqrt_rat(&base_r.checked_pow(ki).ok()?)
                .ok()?
                .to_expr();
            Some(if b.is_inclusive() {
                Bound::closed(val)
            } else {
                Bound::open(val)
            })
        }
    }
}

pub(super) fn expected_poly_log_x(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (eff_op, poly, base_r) = parse_poly_log(op, left, right, var)?;
    let t_crit = sorted_critical(certified_roots(&poly)?)?;
    let samples = cell_samples(&t_crit)?;
    let cell_ok: Vec<bool> = samples
        .iter()
        .map(|t| Some(holds_op(eff_op, poly.eval_surd(t).ok()?.sign_real().ok()?)))
        .collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = t_crit
        .iter()
        .map(|t| Some(holds_op(eff_op, poly.eval_surd(t).ok()?.sign_real().ok()?)))
        .collect::<Option<_>>()?;
    let t_ivs = assemble_intervals(&t_crit, &cell_ok, &pt_ok)?;
    let inc = base_r > Rat::one();
    let mut x_ivs = Vec::new();
    for iv in t_ivs {
        let (b1, b2) = (
            map_bound_tcb(iv.lower(), &base_r, inc)?,
            map_bound_tcb(iv.upper(), &base_r, inc)?,
        );
        x_ivs.push(if inc {
            Interval::new(b1, b2).ok()?
        } else {
            Interval::new(b2, b1).ok()?
        });
    }
    coalesce_intervals(x_ivs, &Condition::empty()).ok()
}
