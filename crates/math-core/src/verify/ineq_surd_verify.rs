//! Independent TCB verification for constant-surd linear (`A*x + B op 0`)
//! and constant-surd-scaled rational (`C * P(x)/Q(x) op 0`) inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Constraint, Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{domain_check, eval, exact_eval, rat_interval, rational_eval, sturm, trig_equiv};

/// Independently verifies constant-surd linear or scaled rational inequalities.
pub(super) fn check_surd_linear(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some(verdict) = check_affine(op, left, right, var, claimed) {
        return Some(verdict);
    }
    check_scaled_rational(ctx, op, left, right, var, claimed)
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

fn check_scaled_rational(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (eff0, expr) = if matches!(right, Expr::Int(v) if v.is_zero()) {
        (op, left)
    } else if matches!(left, Expr::Int(v) if v.is_zero()) {
        (flip_op(op), right)
    } else {
        return None;
    };
    let (const_part, var_part) = split_const_factor(expr, var)?;
    if exact_eval::constant_rational(&const_part).is_some() {
        return None;
    }
    let sign_c = const_sign(&const_part)?;
    if sign_c == Ordering::Equal {
        return None;
    }
    let (numer, denom) = rational_eval::univariate_fraction(&var_part, &Expr::int(0), var)?;
    if denom.is_zero() {
        return None;
    }
    if denom.degree().is_some_and(|d| d >= 1)
        && !domain_check::covers(ctx.active_domain, &Constraint::non_zero(denom.to_expr(var)))
    {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let mut crit = roots_of(&numer)?;
    crit.extend(roots_of(&denom)?);
    if sturm::real_root_count(&numer) != Ok(roots_of(&numer)?.len())
        || sturm::real_root_count(&denom) != Ok(roots_of(&denom)?.len())
    {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let critical = sorted_critical(crit)?;
    let eff_op = if sign_c == Ordering::Greater {
        eff0
    } else {
        flip_op(eff0)
    };
    let expected = build_rat_intervals(&numer, &denom, eff_op, &critical)?;
    let ok = expected.len() == claimed.len()
        && expected.iter().zip(claimed).all(|(e, g)| interval_eq(e, g));
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}

fn build_rat_intervals(
    numer: &UniPoly,
    denom: &UniPoly,
    op: RelOp,
    critical: &[QuadSurd],
) -> Option<Vec<Interval>> {
    let holds_pt = |pt: &QuadSurd| -> Option<bool> {
        let dv = denom.eval_surd(pt).ok()?;
        if dv.is_zero() {
            return Some(false);
        }
        let nv = numer.eval_surd(pt).ok()?;
        let s = nv.checked_div(&dv).ok()?.sign_real().ok()?;
        Some(super::ineq_verify::holds(op, s))
    };
    let samples = cell_samples(critical)?;
    let mut out: Vec<Interval> = Vec::new();
    for (idx, sample) in samples.iter().enumerate() {
        if holds_pt(sample)? {
            let lo = if idx == 0 {
                Bound::neg_inf()
            } else {
                let p = &critical[idx - 1];
                if holds_pt(p)? {
                    Bound::closed(p.to_expr())
                } else {
                    Bound::open(p.to_expr())
                }
            };
            let hi = if idx == critical.len() {
                Bound::pos_inf()
            } else {
                let p = &critical[idx];
                if holds_pt(p)? {
                    Bound::closed(p.to_expr())
                } else {
                    Bound::open(p.to_expr())
                }
            };
            if let Some(prev) = out.last_mut()
                && prev.upper().is_inclusive()
                && lo.is_inclusive()
                && prev.upper().endpoint() == lo.endpoint()
            {
                *prev = Interval::new(prev.lower().clone(), hi).ok()?;
            } else {
                out.push(Interval::new(lo, hi).ok()?);
            }
        } else if idx < critical.len() && holds_pt(&critical[idx])? {
            let p = &critical[idx];
            let already = out.last().is_some_and(|iv| {
                iv.upper().is_inclusive()
                    && matches!(iv.upper().endpoint(), Endpoint::Finite(e) if eval::equivalent(e, &p.to_expr()))
            });
            if !already {
                out.push(
                    Interval::new(Bound::closed(p.to_expr()), Bound::closed(p.to_expr())).ok()?,
                );
            }
        }
    }
    Some(out)
}

fn interval_eq(a: &Interval, b: &Interval) -> bool {
    bound_eq(a.lower(), b.lower()) && bound_eq(a.upper(), b.upper())
}

fn bound_eq(a: &Bound, b: &Bound) -> bool {
    a.is_inclusive() == b.is_inclusive()
        && match (a.endpoint(), b.endpoint()) {
            (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
            (Endpoint::Finite(ea), Endpoint::Finite(eb)) => {
                eval::eval_diff_is_zero(ea, eb) || trig_equiv::equivalent(ea, eb)
            }
            _ => false,
        }
}

fn const_sign(expr: &Expr) -> Option<Ordering> {
    if let Some(v) = exact_eval::constant_expr_value(expr) {
        return v.sign_real().ok();
    }
    if rat_interval::is_interval_positive(expr) {
        return Some(Ordering::Greater);
    }
    if rat_interval::is_interval_negative(expr) {
        return Some(Ordering::Less);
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

fn split_const_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut consts, mut vars) = (Vec::new(), Vec::new());
    for item in items {
        if item.free_symbols().contains(var) {
            vars.push(item.clone());
        } else {
            consts.push(item.clone());
        }
    }
    if consts.is_empty() || vars.is_empty() {
        return None;
    }
    let c = match consts.len() {
        1 => consts.remove(0),
        _ => Expr::mul(consts),
    };
    let v = match vars.len() {
        1 => vars.remove(0),
        _ => Expr::mul(vars),
    };
    Some((c, v))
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
