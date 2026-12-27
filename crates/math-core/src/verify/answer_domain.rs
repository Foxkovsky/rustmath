//! Definedness of claimed values before any algebraic cancellations.
//!
//! A residual identity alone does not certify e.g. a*(a-2)/(a-2) as a
//! solution of x=a. Every emitted value must exist throughout its branch.
//! Only the problem and branch guards supply hypotheses. A claimed domain
//! cannot be used to justify itself.

use super::obligations::VerificationContext;
use super::{
    domain_check, domain_check_imply, param_partition, sym_surd_interval::univariate_implication,
};
use crate::ast::{Answer, BaseSet, Constraint, Domain, Endpoint, Expr, SymbolId, VerifyFailure};
use std::collections::BTreeSet;

pub(super) fn check(ctx: &VerificationContext<'_>) -> Result<(), VerifyFailure> {
    let Some(answer) = ctx.answer else {
        return Ok(());
    };
    if ctx.active_domain.base_set == BaseSet::Complex {
        return Ok(());
    }
    if let Answer::Expr(value) = answer {
        return check_expression(ctx, value);
    }
    if !matches!(
        answer,
        Answer::Conditional { .. }
            | Answer::IntervalSet { .. }
            | Answer::RootSet { .. }
            | Answer::SolutionTuples { .. }
            | Answer::SystemSolution { .. }
    ) {
        return Ok(());
    }
    // Integer answers cannot be certified by treating a real interval or
    // a symbolic real root as a solution over the integers.
    if ctx.active_domain.base_set == BaseSet::Integer {
        match answer {
            Answer::SolutionTuples { .. } => {}
            Answer::RootSet { roots, .. }
                if roots.iter().all(|r| {
                    super::exact_eval::constant_rational(&r.expr).is_some_and(|v| v.is_integer())
                }) => {}
            _ => return Err(VerifyFailure::InvalidConclusion),
        }
    }
    let source = declared_symbols(ctx, answer);
    let mut params = source.clone();
    for target in ctx.target_vars.iter().chain(ctx.target_var) {
        params.remove(target);
    }
    let mut intrinsic =
        param_partition::problem_intrinsic_domain(ctx.original_problem, BaseSet::Real);
    // An endpoint may itself violate a restriction on x (an open end at
    // a pole), but it still has to be a well-defined function of parameters.
    intrinsic
        .constraints
        .retain(|c| c.expr().free_symbols().is_subset(&params));
    if let Answer::Conditional { branches } = answer {
        for branch in branches {
            let mut active = intrinsic.clone();
            for guard in branch.condition.guards() {
                active.insert(guard.constraint());
            }
            if let Some(c) =
                super::system_recip::projection(ctx.original_problem, ctx.target_vars, branch)
            {
                active.insert(c);
            }
            leaf(&branch.answer, &source, &params, &active)?;
        }
        Ok(())
    } else {
        regular_locus(ctx, answer, &mut intrinsic);
        leaf(answer, &source, &params, &intrinsic)
    }
}

// The first step may already have discarded a pole, e.g. (x+y)^0 -> 1.
// Check both directions against the uncancelled rational input.
fn check_expression(ctx: &VerificationContext<'_>, value: &Expr) -> Result<(), VerifyFailure> {
    let input = ctx.original_problem;
    if ctx.active_domain.base_set != BaseSet::Real
        || !crate::poly::rational::is_pure_algebraic_expr(input)
    {
        return Ok(());
    }
    domain_check::check_domain(ctx.active_domain, input, value)?;
    if !domain_check::intrinsic_only(ctx.active_domain, input)
        || !value.free_symbols().is_subset(&input.free_symbols())
    {
        return Err(VerifyFailure::InvalidConclusion);
    }
    Ok(())
}

fn declared_symbols(ctx: &VerificationContext<'_>, answer: &Answer) -> BTreeSet<SymbolId> {
    let mut source = ctx.original_problem.free_symbols();
    // Periodic tuples declare integer indices implicitly. The trigonometric
    // checker independently verifies that each tuple is affine in them.
    if let Answer::SolutionTuples { tuples, .. } = answer
        && super::trig_v43_systems_verify::periodic_system(ctx).is_some()
    {
        for value in tuples.iter().flat_map(|t| t.values()) {
            source.extend(value.free_symbols());
        }
    }
    if let Answer::SystemSolution { free_vars, .. } = answer
        && let Some(axis) = super::ode_system_verify::declared_axis(
            ctx.original_problem,
            ctx.target_vars,
            free_vars,
        )
    {
        source.insert(axis);
        source.extend(free_vars.iter().cloned());
    }
    source
}

// Some system methods explicitly state a result only where their matrix
// is invertible. Derive the relevant determinants again from the problem.
// Arbitrary additional restrictions in the report confer no proof.
fn regular_locus(ctx: &VerificationContext<'_>, answer: &Answer, active: &mut Domain) {
    let Expr::System(eqs) = ctx.original_problem else {
        return;
    };
    let mut include = |p: crate::poly::MultiPoly| {
        if p.as_constant().is_none() && super::sym_surd::nonzero(ctx.active_domain, &p) {
            active.insert(Constraint::NonZero(p.to_expr()));
        }
    };
    match answer {
        Answer::SystemSolution { free_vars, .. } if free_vars.is_empty() => {
            if let Some(det) =
                super::system_verify::linear_determinant(ctx.original_problem, ctx.target_vars)
            {
                include(det);
            }
        }
        Answer::SolutionTuples { .. } => {
            if let Some((det, nums)) =
                super::alg_systems_v43_verify::reciprocal_minors(eqs, ctx.target_vars)
            {
                include(det);
                for n in nums {
                    include(n);
                }
            }
        }
        _ => {}
    }
}

fn leaf(
    answer: &Answer,
    source: &BTreeSet<SymbolId>,
    params: &BTreeSet<SymbolId>,
    active: &Domain,
) -> Result<(), VerifyFailure> {
    let mut required = BTreeSet::new();
    let mut include = |expr: &Expr, free: &[SymbolId]| -> Result<(), VerifyFailure> {
        if expr
            .free_symbols()
            .iter()
            .any(|id| !source.contains(id) || (!params.contains(id) && !free.contains(id)))
        {
            return Err(VerifyFailure::InvalidConclusion);
        }
        domain_check::collect_required(expr, BaseSet::Real, &mut required);
        Ok(())
    };
    match answer {
        Answer::RootSet { roots, .. } => {
            for r in roots {
                include(&r.expr, &[])?;
            }
        }
        Answer::IntervalSet { intervals, .. } => {
            for iv in intervals {
                for b in [iv.lower(), iv.upper()] {
                    if let Endpoint::Finite(e) = b.endpoint() {
                        include(e, &[])?;
                    }
                }
            }
        }
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => {
            for e in assignments.values() {
                include(e, free_vars)?;
            }
        }
        Answer::SolutionTuples { tuples, .. } => {
            for e in tuples.iter().flat_map(|t| t.values()) {
                include(e, &[])?;
            }
        }
        _ => return Ok(()),
    }
    prove_all(active, required)
}

fn prove_all(active: &Domain, required: BTreeSet<Constraint>) -> Result<(), VerifyFailure> {
    for c in required {
        if !domain_check_imply::proves(active, &c)
            && !closed_proof(&c)
            && !log_nonzero(active, &c).unwrap_or(false)
            && univariate_implication(active, &c) != Some(true)
        {
            return Err(VerifyFailure::MissingDomainGuard(c));
        }
    }
    Ok(())
}

/// Guard expressions and extra constraints are claims too. Prove that
/// they are defined before allowing them to justify a cancellation.
pub(super) fn defined(active: &Domain, expr: &Expr) -> bool {
    let mut required = BTreeSet::new();
    domain_check::collect_required(expr, active.base_set, &mut required);
    prove_all(active, required).is_ok()
}

fn closed_proof(c: &Constraint) -> bool {
    use core::cmp::Ordering;
    let e = c.expr();
    if !e.free_symbols().is_empty() {
        return false;
    }
    if let Some(sign) = super::domain_check_const::certified_sign(e) {
        return c.accepts(sign);
    }
    // The exponent's own prerequisites are collected independently.
    matches!(e,Expr::Pow(base,_) if super::domain_check_const::constant_positive(base))
        && c.accepts(Ordering::Greater)
}

// On its intrinsic domain, c + m log_b(u) can vanish only at u=b^(-c/m).
// The argument and base guards are checked independently by the AST walk.
fn log_nonzero(active: &Domain, c: &Constraint) -> Option<bool> {
    use super::exact_eval::constant_rational;
    use super::exact_eval_power::{coefficient_and_log, rational_power};
    let Constraint::NonZero(Expr::Add(terms)) = c else {
        return None;
    };
    let [l, r] = terms.as_slice() else {
        return None;
    };
    let (offset, term) = if let Some(v) = constant_rational(l) {
        (v, r)
    } else {
        (constant_rational(r)?, l)
    };
    let (m, Expr::Func(crate::ast::FuncKind::Log, args)) = coefficient_and_log(term)? else {
        return None;
    };
    let [u, b] = args.as_slice() else {
        return None;
    };
    let base = constant_rational(b)?;
    if !base.is_positive() || base.is_one() {
        return None;
    }
    let power = offset.neg_val().checked_div(&m).ok()?;
    let value = rational_power(&base, &power)?;
    let guard = Constraint::NonZero(Expr::add(vec![u.clone(), Expr::Rat(value.neg_val())]));
    Some(
        domain_check_imply::proves(active, &guard)
            || univariate_implication(active, &guard) == Some(true),
    )
}
