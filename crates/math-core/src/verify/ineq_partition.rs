//! Compare independently reconstructed cuts, chart evidence and answer membership.
//! The samples are strictly inside the open cells. Domain and equality at
//! each cut are separate checks, including when a forbidden point is a zero.
use super::{Fraction, Q, VerificationContext, domain_check, ineq_verify, scan};
use crate::ast::{
    Answer, BaseSet, CriticalPoint, Endpoint, Expr, RelOp, SignInterval, SignValue, Step,
    StepDetail, SymbolId,
};
use core::cmp::Ordering::{self, Equal, Greater, Less};

pub(super) fn check_evidence(
    boundaries: Vec<Q>,
    sign_at: impl Fn(&Q) -> Option<Option<Ordering>>,
    op: RelOp,
    points: &[CriticalPoint],
    intervals: &[SignInterval],
    fraction: Option<&Fraction>,
) -> Option<()> {
    if boundaries.len() != points.len() || intervals.len() != points.len() + 1 {
        return None;
    }
    for (x, p) in boundaries.iter().zip(points) {
        let s = sign_at(x)?;
        if Q::try_from_expr(&p.value).ok()?? != *x
            || p.included != s.is_some_and(|v| ineq_verify::holds(op, v))
            || p.is_pole != s.is_none()
            || p.multiplicity
                != match fraction {
                    Some(f) => f.multiplicity(x)?,
                    None => 1,
                }
        {
            return None;
        }
    }
    for (i, iv) in intervals.iter().enumerate() {
        let x = Q::try_from_expr(iv.test_point.as_ref()?).ok()??;
        if iv
            .test_value
            .as_ref()
            .is_some_and(|e| !fraction.is_some_and(|f| f.verifies_value(&x, e)))
            || (i > 0 && x.cmp_real(&boundaries[i - 1]).ok()? != Greater)
            || (i < points.len() && x.cmp_real(&boundaries[i]).ok()? != Less)
        {
            return None;
        }
        let s = sign_at(&x)?;
        let sign = match s {
            Some(Greater) => SignValue::Pos,
            Some(Less) => SignValue::Neg,
            None => SignValue::Undefined,
            Some(Equal) => SignValue::Zero,
        };
        if sign != iv.sign || iv.selected != s.is_some_and(|v| ineq_verify::holds(op, v)) {
            return None;
        }
    }
    Some(())
}
pub(super) fn valid(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    allow_implicit: bool,
    boundaries: Vec<Q>,
    op: RelOp,
    sign_at: impl Fn(&Q) -> Option<Option<Ordering>>,
) -> Option<()> {
    match &step.detail {
        Some(StepDetail::SignChart { var: x, .. }) if x == var => {}
        // A standalone M2 proof can provide only the intervals. We still reconstruct
        // every cut from the problem and compare all open cells and endpoints.
        None if allow_implicit => {}
        _ => return None,
    }
    if ctx.active_domain.base_set != BaseSet::Real
        || step.before != step.after
        || !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        || !domain_check::records_zero_powers(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    domain_check::check_domain(ctx.active_domain, ctx.original_problem, &Expr::int(0)).ok()?;
    let guarded = crate::poly::unipoly::coordinate::needs_zero_power_guard(ctx.original_problem);
    valid_set(ctx, var, boundaries, |point| {
        let sign = sign_at(point)?;
        // Re-evaluate the guards of the original AST, before any substitutions.
        if guarded && scan::in_intrinsic_domain(ctx, var, point)? != sign.is_some() {
            return None;
        }
        Some(sign.is_some_and(|s| ineq_verify::holds(op, s)))
    })
}

/// Check both inclusions. Cuts of the input alone would miss a gap or
/// a spurious island lying entirely inside a cell of constant truth.
pub(in super::super) fn valid_set(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    mut boundaries: Vec<Q>,
    selected: impl Fn(&Q) -> Option<bool>,
) -> Option<()> {
    let intervals = match ctx.answer? {
        Answer::IntervalSet { var: x, intervals }
            if x == var && !intervals.is_empty() && intervals.len() <= 32 =>
        {
            intervals.as_slice()
        }
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => &[],
        _ => return None,
    };
    ineq_verify::validate_intervals(intervals)?;
    for iv in intervals {
        for bound in [iv.lower(), iv.upper()] {
            if let Endpoint::Finite(e) = bound.endpoint() {
                boundaries.push(Q::try_from_expr(e).ok()??);
            }
        }
    }
    let points = scan::sorted_critical(boundaries)?;
    for point in scan::cell_samples(&points)?.iter().chain(&points) {
        if selected(point)? != scan::point_in_intervals(intervals, point) {
            return None;
        }
    }
    Some(())
}
