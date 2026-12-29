//! Independently recover the candidate numerator and its excluded factors.
//! A canceled pole can have arbitrary multiplicity in the reduced numerator.

use super::obligations::{VerificationContext, target_symbol};
use super::rational_eval::univariate_fraction;
use super::{complex_verify, domain_check, eval};
use crate::ast::{Answer, BaseSet, Constraint, Expr, RelOp, SymbolId, VerifyFailure};
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeSet;

fn fraction(ctx: &VerificationContext<'_>, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    if ctx.active_domain.base_set == BaseSet::Complex
        && eval::contains_real_only_op(ctx.original_problem)
    {
        return None;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    univariate_fraction(left, right, var)
}

pub(super) fn has_rational_residual(ctx: &VerificationContext<'_>, var: &SymbolId) -> bool {
    fraction(ctx, var).is_some()
}

pub(super) fn required(problem: &Expr, base_set: BaseSet) -> BTreeSet<Constraint> {
    let mut guards = BTreeSet::new();
    domain_check::collect_required(problem, base_set, &mut guards);
    guards
}

/// Check the complex domain against the input, never against the solution's
/// own assumptions. Real sign implications are not valid over C.
pub(super) fn check_domain(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    let active = ctx.active_domain;
    if active.base_set != BaseSet::Complex {
        return None;
    }
    let var = target_symbol(ctx, ctx.original_problem)?;
    fraction(ctx, &var)?;
    let intrinsic = required(ctx.original_problem, BaseSet::Complex);
    let mut claimed = active.constraints.clone();
    for guard in &active.constraints {
        domain_check::collect_required(guard.expr(), BaseSet::Complex, &mut claimed);
    }
    if !equivalent_poles(&intrinsic, &claimed, &var) {
        let missing = intrinsic.symmetric_difference(&claimed).next()?;
        return Some(VerifyFailure::MissingDomainGuard(missing.clone()));
    }
    if let Some(Answer::Identity(domain)) = ctx.answer
        && domain != active
    {
        return Some(VerifyFailure::IdentityUnproved);
    }
    None
}

fn equivalent_poles(
    left: &BTreeSet<Constraint>,
    right: &BTreeSet<Constraint>,
    var: &SymbolId,
) -> bool {
    if left == right {
        return true;
    }
    let (Some(a), Some(b)) = (poles(left, var), poles(right, var)) else {
        return false;
    };
    covered(&a, &b) && covered(&b, &a)
}

pub(super) fn poles(guards: &BTreeSet<Constraint>, var: &SymbolId) -> Option<Vec<UniPoly>> {
    let mut polys = Vec::new();
    for guard in guards {
        let Constraint::NonZero(e) = guard else {
            return None;
        };
        let (n, d) = univariate_fraction(e, &Expr::int(0), var)?;
        for p in [n, d] {
            if p.degree()? > 0 {
                polys.push(p);
            }
        }
    }
    Some(polys)
}

fn covered(requested: &[UniPoly], known: &[UniPoly]) -> bool {
    requested.iter().all(|p| {
        let mut rest = p.clone();
        known.iter().all(|g| remove_poles(&mut rest, g).is_some()) && rest.degree() == Some(0)
    })
}

/// Over either field only intrinsic exclusions may eliminate roots.
pub(super) fn reduced_unipoly(ctx: &VerificationContext<'_>, var: &SymbolId) -> Option<UniPoly> {
    if let Some((p, d)) = fraction(ctx, var) {
        without_poles(ctx, var, p, d)
    } else {
        power_numerator(ctx, var)
    }
}

/// On the original domain a nonzero analytic factor relates the power
/// residual to this exponent. Both have the same zeros and orders.
pub(super) fn power_numerator(ctx: &VerificationContext<'_>, var: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    let (p, d) = super::exp_eq_verify::exponent_fraction(left, right, var)?;
    without_poles(ctx, var, p, d)
}

fn without_poles(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    mut p: UniPoly,
    d: UniPoly,
) -> Option<UniPoly> {
    if p.is_zero() {
        return None;
    }
    remove_poles(&mut p, &d)?;
    saturate(ctx, var, &mut p)?;
    Some(p)
}

fn saturate(ctx: &VerificationContext<'_>, var: &SymbolId, p: &mut UniPoly) -> Option<()> {
    for guard in required(ctx.original_problem, ctx.active_domain.base_set) {
        if let Constraint::NonZero(e) = guard
            && let Some((n, d)) = univariate_fraction(&e, &Expr::int(0), var)
        {
            remove_poles(p, &n)?;
            remove_poles(p, &d)?;
        }
    }
    Some(())
}

fn remove_poles(p: &mut UniPoly, guard: &UniPoly) -> Option<()> {
    if guard.degree()? > 0 {
        while p.degree()? > 0 {
            let g = p.checked_gcd(guard).ok()?;
            if g.degree()? == 0 {
                break;
            }
            let (q, r) = p.checked_div_rem(&g).ok()?;
            if !r.is_zero() || q.degree()? >= p.degree()? {
                return None;
            }
            *p = q;
        }
    }
    Some(())
}

/// The solver enumerates roots of the coprime numerator before rejecting
/// poles. The square-free degree of the removed factor counts distinct
/// discarded candidates over C even when a pole occurs multiple times.
pub(super) fn complex_filter(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    discarded: &[Expr],
) -> Option<UniPoly> {
    let (n, d) = fraction(ctx, var)?;
    if n.is_zero() {
        return None;
    }
    let (candidate, _) = super::rational_eval::coprime(&n, &d)?;
    let mut kept = candidate.clone();
    saturate(ctx, var, &mut kept)?;
    let (excluded, rem) = candidate.checked_div_rem(&kept).ok()?;
    if !rem.is_zero() {
        return None;
    }
    let repeated = excluded.checked_gcd(&excluded.derivative().ok()?).ok()?;
    if excluded.degree()?.checked_sub(repeated.degree()?)? != discarded.len() {
        return None;
    }
    let equation = excluded.to_expr(var);
    for (i, candidate) in discarded.iter().enumerate() {
        if !complex_verify::vanishes_at(&equation, var, candidate)
            || discarded[..i]
                .iter()
                .any(|d| complex_verify::equivalent(d, candidate))
        {
            return None;
        }
    }
    Some(kept)
}

pub(super) fn complex_identity(ctx: &VerificationContext<'_>, var: &SymbolId) -> bool {
    fraction(ctx, var).is_some_and(|(numer, denom)| numer.is_zero() && !denom.is_zero())
}
