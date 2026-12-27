//! Independent TCB verifiers for finite root-set (`check_roots`) and
//! empty-set (`check_no_solution`) conclusions in extended trig problems.
//!
//! Strictly enforces `Proved` vs `Numeric` honesty: `Proved` returns `true`
//! ONLY on exact symbolic proofs (never on numeric grid scans).

#![forbid(unsafe_code)]

use crate::ast::{Answer, BaseSet, Completeness, Confidence, Expr, Root, Step, StepKind, SymbolId};

use super::super::chain_equiv::chain_equiv;
use super::super::domain_check::intrinsic_only;
use super::super::obligations::VerificationContext;
use super::bounds;
use super::eq::split_1var_problem;
use super::util::{tcb_eval_const, tcb_guards, tcb_has_trig_or_inv, tcb_point_satisfies};

/// Independently verifies finite `Answer::RootSet` conclusions.
pub(crate) fn check_roots(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !tcb_has_trig_or_inv(ctx.original_problem)
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return false;
    }
    let Some(Answer::RootSet {
        roots,
        completeness,
    }) = ctx.answer
    else {
        return false;
    };
    if roots.is_empty() || roots.len() > 64 || ctx.target_vars.len() != 1 {
        return false;
    }
    let var = &ctx.target_vars[0];
    if step.confidence == Confidence::Proved {
        return roots.len() == 1
            && roots[0].multiplicity == 1
            && bounds::unique(ctx.original_problem, var, &roots[0].expr);
    }
    let Some((eqs, ineqs)) = split_1var_problem(ctx.original_problem, var) else {
        return false;
    };
    *completeness == Completeness::SoundOnly
        && roots.iter().all(|r| r.multiplicity == 1)
        && verify_distinct_roots(roots, &eqs, &ineqs, &tcb_guards(ctx.original_problem), var)
            .is_some()
}

fn verify_distinct_roots(
    roots: &[Root],
    eqs: &[&Expr],
    ineqs: &[&Expr],
    guards: &std::collections::BTreeSet<crate::ast::Constraint>,
    var: &SymbolId,
) -> Option<Vec<f64>> {
    let mut vals = Vec::with_capacity(roots.len());
    for r in roots {
        if !r.expr.free_symbols().is_empty() {
            return None;
        }
        let x = tcb_eval_const(&r.expr)?;
        if !tcb_point_satisfies(eqs, ineqs, guards, var, x) {
            return None;
        }
        if vals.iter().any(|&p: &f64| (p - x).abs() < 1e-5) {
            return None;
        }
        vals.push(x);
    }
    Some(vals)
}

/// Independently verifies `Answer::NoSolution` conclusions (`Obligation::NoSolutionProof`).
pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !tcb_has_trig_or_inv(ctx.original_problem)
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return false;
    }
    if !matches!(
        ctx.answer,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real
        })
    ) || ctx.target_vars.len() != 1
    {
        return false;
    }
    bounds::impossible(ctx.original_problem, &ctx.target_vars[0])
}
