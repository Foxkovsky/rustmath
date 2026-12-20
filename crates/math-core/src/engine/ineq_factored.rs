//! High-degree factored polynomial and rational inequalities
//! `c * prod_i (p_i(x))^{e_i} op 0` solved directly from factor roots and
//! exponent parities without expanding the high-degree product.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::relation;
use super::ineq_roots::{finish, intervals_from_checks, residual_expr, roots_of, sorted_roots};
use super::ineq_steps::{critical_points, interval_tests, prepend};
use super::kernels::KernelOutcome;

const MAX_FACTORS: usize = 16;
const MAX_EXP_ABS: i64 = 32;
const MAX_FACTOR_DEGREE: usize = 4;

struct FactorTerm {
    poly: UniPoly,
    base_expr: Expr,
    exp: i64,
}

struct FactoredForm {
    op: RelOp,
    coeff_sign: i8,
    factors: Vec<FactorTerm>,
    total_degree: u64,
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Pow(b, e) => {
            let Expr::Int(k) = e.as_ref() else {
                return None;
            };
            let exp = i32::try_from(k.to_i64()?).ok()?;
            if !(-8..=8).contains(&exp) {
                return None;
            }
            const_rat(b)?.checked_pow(exp).ok()
        }
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |acc, item| {
            acc.checked_mul(&const_rat(item)?).ok()
        }),
        Expr::Add(items) => items.iter().try_fold(Rat::zero(), |acc, item| {
            acc.checked_add(&const_rat(item)?).ok()
        }),
        _ => None,
    }
}

fn is_zero_expr(expr: &Expr) -> bool {
    const_rat(expr).is_some_and(|r| r.is_zero())
}

fn collect_factors(
    expr: &Expr,
    var: &SymbolId,
    mult_exp: i64,
    coeff: &mut Rat,
    out: &mut Vec<FactorTerm>,
) -> Option<()> {
    if out.len() > MAX_FACTORS {
        return None;
    }
    if let Some(r) = const_rat(expr) {
        if r.is_zero() {
            return None;
        }
        let p = i32::try_from(mult_exp).ok()?;
        let val = r.checked_pow(p).ok()?;
        *coeff = coeff.checked_mul(&val).ok()?;
        return Some(());
    }
    match expr {
        Expr::Mul(items) if !items.is_empty() => {
            for item in items {
                collect_factors(item, var, mult_exp, coeff, out)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let e = k.to_i64()?;
            let combined = mult_exp.checked_mul(e)?;
            if combined == 0 || combined.abs() > MAX_EXP_ABS {
                return None;
            }
            collect_factors(base, var, combined, coeff, out)
        }
        _ => {
            let poly = UniPoly::from_expr(expr, var).ok()??;
            let deg = poly.degree()?;
            if deg == 0 || deg > MAX_FACTOR_DEGREE {
                return None;
            }
            out.push(FactorTerm {
                poly,
                base_expr: expr.clone(),
                exp: mult_exp,
            });
            Some(())
        }
    }
}

fn parse_factored(problem: &Expr, var: &SymbolId) -> Option<FactoredForm> {
    let (raw_op, left, right) = relation(problem)?;
    if matches!(raw_op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (op, target) = if is_zero_expr(right) {
        (raw_op, left)
    } else if is_zero_expr(left) {
        (flip_op(raw_op), right)
    } else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut factors = Vec::new();
    collect_factors(target, var, 1, &mut coeff, &mut factors)?;
    if factors.is_empty() || coeff.is_zero() {
        return None;
    }
    let total_degree: u64 = factors.iter().try_fold(0u64, |acc, f| {
        let deg = u64::try_from(f.poly.degree()?).ok()?;
        acc.checked_add(deg.checked_mul(f.exp.unsigned_abs())?)
    })?;
    if total_degree <= 8 {
        return None;
    }
    let coeff_sign = if coeff.is_positive() { 1 } else { -1 };
    Some(FactoredForm {
        op,
        coeff_sign,
        factors,
        total_degree,
    })
}

/// True when `problem` is a high-degree (`total_degree > 8`) factored inequality
/// `c * prod_i (p_i(x))^{e_i} op 0` whose factors all have degree `<= 4`.
pub(crate) fn matches_factored_ineq(problem: &Expr, var: &SymbolId) -> bool {
    parse_factored(problem, var).is_some_and(|f| f.total_degree > 8)
}

fn eval_poly_surd(poly: &UniPoly, x: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    let Some(deg) = poly.degree() else {
        return Ok(QuadSurd::from_rat(&Rat::zero()));
    };
    let mut acc = QuadSurd::from_rat(&poly.coeff(deg));
    for i in (0..deg).rev() {
        acc = acc.checked_mul(x)?;
        acc = acc.checked_add(&QuadSurd::from_rat(&poly.coeff(i)))?;
    }
    Ok(acc)
}

fn eval_sign(form: &FactoredForm, x: &QuadSurd) -> Result<Option<i8>, Unsupported> {
    let mut sign = form.coeff_sign;
    for factor in &form.factors {
        let val = eval_poly_surd(&factor.poly, x)?;
        match val.sign_real()? {
            Ordering::Equal => return Ok(None),
            Ordering::Less => {
                if factor.exp & 1 != 0 {
                    sign = -sign;
                }
            }
            Ordering::Greater => {}
        }
    }
    Ok(Some(sign))
}

fn point_status(form: &FactoredForm, x: &QuadSurd) -> Result<(bool, bool), Unsupported> {
    let (mut is_pole, mut is_zero) = (false, false);
    for factor in &form.factors {
        if eval_poly_surd(&factor.poly, x)?.is_zero() {
            if factor.exp < 0 {
                is_pole = true;
            } else {
                is_zero = true;
            }
        }
    }
    Ok((is_pole, is_zero))
}

fn op_holds_sign(op: RelOp, sign: i8) -> bool {
    match op {
        RelOp::Lt => sign < 0,
        RelOp::Le => sign <= 0,
        RelOp::Gt => sign > 0,
        RelOp::Ge => sign >= 0,
        _ => false,
    }
}

/// Solves a high-degree factored polynomial or rational inequality directly.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(form) = parse_factored(problem, var) else {
        return Ok(None);
    };
    let mut all_roots = Vec::new();
    let mut guards = Vec::new();
    for factor in &form.factors {
        all_roots.extend(roots_of(&factor.poly)?);
        if factor.exp < 0 {
            guards.push(Constraint::NonZero(factor.base_expr.clone()));
        }
    }
    let critical = sorted_roots(all_roots)?;
    let intervals = intervals_from_checks(
        &critical,
        |sample| Ok(eval_sign(&form, sample)?.is_some_and(|s| op_holds_sign(form.op, s))),
        |root| {
            let (is_pole, is_zero) = point_status(&form, root)?;
            Ok(!is_pole && is_zero && matches!(form.op, RelOp::Le | RelOp::Ge))
        },
    )?;
    let Some(outcome) = finish(current, var, intervals, guards)? else {
        return Ok(None);
    };
    let mut prefix = Vec::new();
    if let Some(step) = critical_points(current, var, &critical) {
        prefix.push(step);
    }
    let residual = residual_expr(current);
    if let Some(step) = interval_tests(current, var, &residual, &critical) {
        prefix.push(step);
    }
    Ok(Some(if prefix.is_empty() {
        outcome
    } else {
        prepend(outcome, prefix)
    }))
}
