//! Independent verification for constant-surd linear inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;

use super::interval_scan::rel_parts;
use super::obligations::VerificationContext;
use super::{domain_check, eval, exact_eval, trig_equiv};

/// Scaled rational products go through the ordinary fraction checker.
pub(super) fn check_surd_linear(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    check_affine(op, left, right, var, claimed)
}

/// Evaluates the exact sign of `left - right` at `point` for constant-surd inequalities.
pub(crate) fn sign_at(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<Ordering> {
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let substituted = domain_check::substitute_expr(&diff, var, &point.to_expr());
    const_sign(&substituted)
}

fn check_affine(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (la, lb) = extract_affine(left, var)?;
    let (ra, rb) = extract_affine(right, var)?;
    let a = Expr::add(vec![la, Expr::mul(vec![Expr::int(-1), ra])]);
    let b = Expr::add(vec![lb, Expr::mul(vec![Expr::int(-1), rb])]);
    if !a.free_symbols().is_empty() || !b.free_symbols().is_empty() {
        return None;
    }
    // Let the standard rational verifier handle purely rational linear inequalities.
    if exact_eval::constant_rational(&a).is_some() && exact_eval::constant_rational(&b).is_some() {
        return None;
    }
    let sign_a = const_sign(&a)?;
    if sign_a == Ordering::Equal {
        let sign_b = const_sign(&b)?;
        let expected_all = super::ineq_verify::holds(op, sign_b);
        let ok = if expected_all {
            claimed.len() == 1
                && matches!(claimed[0].lower().endpoint(), Endpoint::NegInf)
                && matches!(claimed[0].upper().endpoint(), Endpoint::PosInf)
        } else {
            claimed.is_empty()
        };
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    let eff_op = if sign_a == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let ok = match_half_line(eff_op, &a, &b, claimed);
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}

fn match_half_line(op: RelOp, a: &Expr, b: &Expr, claimed: &[Interval]) -> bool {
    let root_ok = |x0: &Expr| -> bool {
        let residual = Expr::add(vec![Expr::mul(vec![a.clone(), x0.clone()]), b.clone()]);
        eval::eval_diff_is_zero(&residual, &Expr::int(0))
            || exact_eval::constant_expr_value(&residual) == Some(eval::zero_surd())
            || trig_equiv::equivalent(&residual, &Expr::int(0))
    };
    match op {
        RelOp::Lt | RelOp::Le => {
            let [iv] = claimed else {
                return false;
            };
            matches!(iv.lower().endpoint(), Endpoint::NegInf)
                && iv.upper().is_inclusive() == (op == RelOp::Le)
                && matches!(iv.upper().endpoint(), Endpoint::Finite(x0) if root_ok(x0))
        }
        RelOp::Gt | RelOp::Ge => {
            let [iv] = claimed else {
                return false;
            };
            matches!(iv.upper().endpoint(), Endpoint::PosInf)
                && iv.lower().is_inclusive() == (op == RelOp::Ge)
                && matches!(iv.lower().endpoint(), Endpoint::Finite(x0) if root_ok(x0))
        }
        RelOp::Neq => {
            let [iv1, iv2] = claimed else {
                return false;
            };
            matches!(iv1.lower().endpoint(), Endpoint::NegInf)
                && matches!(iv2.upper().endpoint(), Endpoint::PosInf)
                && !iv1.upper().is_inclusive()
                && !iv2.lower().is_inclusive()
                && matches!(
                    (iv1.upper().endpoint(), iv2.lower().endpoint()),
                    (Endpoint::Finite(x1), Endpoint::Finite(x2)) if root_ok(x1) && root_ok(x2)
                )
        }
        RelOp::Eq => false,
    }
}

fn const_sign(expr: &Expr) -> Option<Ordering> {
    if let Some(sign) = super::domain_check_const::certified_sign(expr) {
        return Some(sign);
    }
    if eval::eval_diff_is_zero(expr, &Expr::int(0)) {
        return Some(Ordering::Equal);
    }
    None
}

fn extract_affine(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    if !expr.free_symbols().contains(var) {
        return Some((Expr::int(0), expr.clone()));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Expr::int(1), Expr::int(0))),
        Expr::Add(items) => {
            let (mut a_terms, mut b_terms) = (Vec::new(), Vec::new());
            for item in items {
                let (a, b) = extract_affine(item, var)?;
                if !matches!(a, Expr::Int(ref v) if v.is_zero()) {
                    a_terms.push(a);
                }
                if !matches!(b, Expr::Int(ref v) if v.is_zero()) {
                    b_terms.push(b);
                }
            }
            let a = match a_terms.len() {
                0 => Expr::int(0),
                1 => a_terms.remove(0),
                _ => Expr::add(a_terms),
            };
            let b = match b_terms.len() {
                0 => Expr::int(0),
                1 => b_terms.remove(0),
                _ => Expr::add(b_terms),
            };
            Some((a, b))
        }
        Expr::Mul(items) => {
            let mut consts = Vec::new();
            let mut lin = None;
            for item in items {
                if !item.free_symbols().contains(var) {
                    consts.push(item.clone());
                } else if lin.is_none() {
                    lin = Some(extract_affine(item, var)?);
                } else {
                    return None;
                }
            }
            let (a, b) = lin?;
            let scale = match consts.len() {
                0 => Expr::int(1),
                1 => consts.remove(0),
                _ => Expr::mul(consts),
            };
            Some((Expr::mul(vec![scale.clone(), a]), Expr::mul(vec![scale, b])))
        }
        _ => None,
    }
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}
