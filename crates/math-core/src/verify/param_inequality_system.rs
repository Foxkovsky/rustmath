//! Derive both endpoints from the input, using only the verified branch guard.
use super::super::sym_surd::Sign;
use super::super::sym_surd_check::sign_of;
use super::{
    Answer, BranchReport, ConditionalBranch, Expr, Obligation, RelOp, SymbolId,
    VerificationContext, VerifyFailure,
};
use crate::ast::{BaseSet, Bound, Confidence, Endpoint, StepKind, StepReport};
use crate::poly::multivar::MultiPoly as P;

struct Ray {
    lower: bool,
    closed: bool,
    value: P,
}

fn ray(row: &Expr, x: &SymbolId) -> Option<Ray> {
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(row) {
        return None;
    }
    let Expr::Rel(op, l, r) = row else {
        return None;
    };
    let p = P::from_expr(r)
        .ok()??
        .checked_sub(&P::from_expr(l).ok()??)
        .ok()?;
    let coeff = p.coeffs_in(x);
    if p.degree_in(x) != 1 {
        return None;
    }
    let a = coeff.get(&1)?.as_constant()?;
    let value = coeff
        .get(&0)
        .cloned()
        .unwrap_or_else(P::zero)
        .checked_scale(&a.neg_val().checked_recip().ok()?)
        .ok()?;
    Some(Ray {
        lower: matches!(op, RelOp::Gt | RelOp::Ge) == a.is_negative(),
        closed: matches!(op, RelOp::Ge | RelOp::Le),
        value,
    })
}

fn matches_bound(b: &Bound, closed: bool, value: &P) -> Option<bool> {
    let Endpoint::Finite(e) = b.endpoint() else {
        return None;
    };
    Some(
        b.is_inclusive() == closed
            && crate::poly::unipoly::total_polynomial(e)
            && P::from_expr(e).ok()?? == *value,
    )
}

fn prove_same_direction(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    a: &Ray,
    b: &Ray,
    x: &SymbolId,
) -> Option<bool> {
    let diff = a.value.checked_sub(&b.value).ok()?;
    let (win_val, win_closed) = match (a.lower, sign_of(ctx.active_domain, &diff)?) {
        (true, Sign::Positive) | (false, Sign::Negative) => (&a.value, a.closed),
        (true, Sign::Negative) | (false, Sign::Positive) => (&b.value, b.closed),
        (_, Sign::Zero) => (&a.value, a.closed && b.closed),
        _ => return None,
    };
    let (Obligation::IntervalSignProof, Answer::IntervalSet { var, intervals }) =
        (&step.obligation, ctx.answer?)
    else {
        return Some(false);
    };
    if var != x {
        return Some(false);
    }
    let [iv] = intervals.as_slice() else {
        return Some(false);
    };
    if a.lower {
        Some(
            matches_bound(iv.lower(), win_closed, win_val)?
                && matches!(iv.upper().endpoint(), Endpoint::PosInf),
        )
    } else {
        Some(
            matches!(iv.lower().endpoint(), Endpoint::NegInf)
                && matches_bound(iv.upper(), win_closed, win_val)?,
        )
    }
}

fn prove(ctx: &VerificationContext<'_>, branch: &ConditionalBranch) -> Option<StepReport> {
    let [x] = ctx.target_vars else { return None };
    let [step] = branch.steps.as_slice() else {
        return None;
    };
    let Expr::System(rows) = ctx.original_problem else {
        return None;
    };
    let [a, b] = rows.as_slice() else { return None };
    if ctx.active_domain.base_set != BaseSet::Real
        || step.before != *ctx.original_problem
        || step.before != step.after
        || step.kind != StepKind::Conclusion
        || step.detail.is_some()
        || !step.substeps.is_empty()
        || !step.args.is_empty()
        || step.confidence != Confidence::Proved
        || branch
            .condition
            .guards()
            .iter()
            .any(|g| g.lhs().free_symbols().contains(x))
    {
        return None;
    }
    let (a, b) = (ray(a, x)?, ray(b, x)?);
    if a.lower == b.lower {
        let valid = prove_same_direction(ctx, step, &a, &b, x)?;
        return valid.then(|| StepReport::new(0, step.rule.clone(), Some(Confidence::Proved)));
    }
    let (lo, hi) = if a.lower { (a, b) } else { (b, a) };
    let width = hi.value.checked_sub(&lo.value).ok()?;
    let exists = match sign_of(ctx.active_domain, &width)? {
        Sign::Positive => true,
        Sign::Negative => false,
        Sign::Zero => lo.closed && hi.closed,
        _ => return None,
    };
    let valid = match (&step.obligation, ctx.answer?) {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => !exists,
        (Obligation::IntervalSignProof, Answer::IntervalSet { var, intervals })
            if exists && var == x =>
        {
            let [iv] = intervals.as_slice() else {
                return None;
            };
            matches_bound(iv.lower(), lo.closed, &lo.value)?
                && matches_bound(iv.upper(), hi.closed, &hi.value)?
        }
        _ => false,
    };
    valid.then(|| StepReport::new(0, step.rule.clone(), Some(Confidence::Proved)))
}

pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
    index: usize,
) -> BranchReport {
    match prove(ctx, branch) {
        Some(report) => BranchReport::new(index, vec![report], vec![]),
        None => BranchReport::new(index, vec![], vec![VerifyFailure::IntervalSignMismatch]),
    }
}
