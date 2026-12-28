//! Fallback solver for generalized exponential equations:
//! - Common-base exponential products with non-polynomial exponents `E(x) = 0`.
//! - Polynomial & multi-base homogeneous equations in `t = B^{u(x)}` (with
//!   arbitrary `u(x)` such as `x^2`, `1/x`, `sqrt(f(x))`).
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, InjectiveKind, MethodId,
    Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, StepKind, SymbolId, Unsupported,
};
use crate::verify::verify;

use super::exp_subst_common::{eval_const_rat, has_var_exp};
use super::exp_subst_parse::{ExpReduction, reduce_exp_equation};
use super::poly_extract::rat_expr;

fn make_step(
    rule: &str,
    before: Expr,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    kind: StepKind,
) -> Step {
    Step {
        rule: RuleId::new(rule),
        before,
        after,
        obligation,
        confidence: Confidence::Proved,
        args,
        kind,
        detail: None,
        substeps: Vec::new(),
    }
}

fn collect_neg_pow_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            if eval_const_rat(e).is_some_and(|r| r.is_negative()) && b.free_symbols().contains(var)
            {
                let g = Constraint::non_zero(b.as_ref().clone());
                if !out.contains(&g) {
                    out.push(g);
                }
            }
            collect_neg_pow_guards(b, var, out);
            collect_neg_pow_guards(e, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_neg_pow_guards(x, var, out);
            }
        }
        Expr::Rel(_, a, b) => {
            collect_neg_pow_guards(a, var, out);
            collect_neg_pow_guards(b, var, out);
        }
        _ => {}
    }
}

fn filter_roots(
    candidates: Vec<Root>,
    domain: &Domain,
    input: &Expr,
    var: &SymbolId,
    kept: &mut Vec<Root>,
    discarded: &mut Vec<Expr>,
) -> Option<()> {
    for r in candidates {
        let pt = crate::canon::surd::QuadSurd::try_from_expr(&r.expr).ok()??;
        if crate::verify::violated_constraint(domain, input, var, &pt).is_none() {
            if !kept.iter().any(|prev| prev.expr == r.expr) {
                kept.push(r);
            }
        } else if !discarded.contains(&r.expr) {
            discarded.push(r.expr);
        }
    }
    Some(())
}

fn finalize_solution(
    input: &Expr,
    var: SymbolId,
    domain: Domain,
    mut steps: Vec<Step>,
    kept: Vec<Root>,
    discarded: Vec<Expr>,
    completeness: Completeness,
) -> Option<(Solution, Report)> {
    let last_expr = steps.last()?.after.clone();
    let (answer, final_ob) = if kept.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            Answer::RootSet {
                roots: kept,
                completeness,
            },
            Obligation::DomainFilter {
                discarded: discarded.clone(),
            },
        )
    };
    steps.push(make_step(
        "exp_quad_roots",
        last_expr.clone(),
        last_expr,
        final_ob,
        discarded,
        StepKind::Conclusion,
    ));
    let sol = Solution {
        problem: input.clone(),
        method: MethodId::ExponentialEqStandard,
        steps,
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 0,
        target_vars: vec![var],
    };
    let rep = verify(&sol);
    rep.passed().then_some((sol, rep))
}

fn extract_inner_roots(inner: &Solution) -> Option<(Vec<Root>, Vec<Expr>, Completeness)> {
    match &inner.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let mut disc = Vec::new();
            for s in &inner.steps {
                if let Obligation::DomainFilter { discarded } = &s.obligation {
                    disc.extend(discarded.iter().cloned());
                }
            }
            Some((roots.clone(), disc, *completeness))
        }
        Answer::NoSolution { .. } => Some((Vec::new(), Vec::new(), Completeness::Complete)),
        _ => None,
    }
}

fn finish_single_real_order(
    input: &Expr,
    reduced: Expr,
    var: SymbolId,
    inner: &Solution,
    guards: Vec<Constraint>,
) -> Option<(Solution, Report)> {
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    let prefix = vec![make_step(
        "exp_eq_same_base",
        input.clone(),
        reduced.clone(),
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpSameBase,
        },
        Vec::new(),
        StepKind::Transform,
    )];
    super::ineq_real::finish_filtered_real_order(
        input,
        reduced,
        var,
        inner,
        domain,
        prefix,
        MethodId::ExponentialEqStandard,
    )
}

fn solve_single_reduced(
    input: &Expr,
    reduced: Expr,
    var: SymbolId,
    mut guards: Vec<Constraint>,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    collect_neg_pow_guards(input, &var, &mut guards);
    let (inner, _) = super::api::solve_with_report(&reduced, opts).ok()?;
    if matches!(
        inner.steps.last().map(|s| &s.obligation),
        Some(Obligation::RealOrder(_))
    ) {
        return finish_single_real_order(input, reduced, var, &inner, guards);
    }
    let (candidates, mut discarded, inner_comp) = extract_inner_roots(&inner)?;
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    domain.constraints.extend(inner.domain.constraints);
    let mut kept = Vec::new();
    filter_roots(candidates, &domain, input, &var, &mut kept, &mut discarded)?;
    let mut steps = Vec::with_capacity(inner.steps.len() + 2);
    steps.push(make_step(
        "exp_eq_same_base",
        input.clone(),
        reduced,
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpSameBase,
        },
        Vec::new(),
        StepKind::Transform,
    ));
    steps.extend(
        inner
            .steps
            .into_iter()
            .filter(|s| s.kind == StepKind::Transform),
    );
    finalize_solution(
        input,
        var.clone(),
        domain.clone(),
        steps.clone(),
        kept.clone(),
        discarded.clone(),
        Completeness::Complete,
    )
    .or_else(|| {
        (inner_comp != Completeness::Complete)
            .then(|| finalize_solution(input, var, domain, steps, kept, discarded, inner_comp))
            .flatten()
    })
}

fn solve_multi_branches(
    input: &Expr,
    u: Expr,
    targets: Vec<crate::num::Rat>,
    factored: Expr,
    var: SymbolId,
    mut guards: Vec<Constraint>,
    opts: &Opts,
) -> Option<(Solution, Report)> {
    if let Some(res) =
        solve_single_reduced(input, factored.clone(), var.clone(), guards.clone(), opts)
    {
        return Some(res);
    }
    collect_neg_pow_guards(input, &var, &mut guards);
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    let (mut kept, mut discarded) = (Vec::new(), Vec::new());
    for k in targets {
        let eq = Expr::rel(RelOp::Eq, u.clone(), rat_expr(&k));
        let (inner, _) = super::api::solve_with_report(&eq, opts).ok()?;
        domain.constraints.extend(inner.domain.constraints);
        if let Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } = inner.answer
        {
            filter_roots(roots, &domain, input, &var, &mut kept, &mut discarded)?;
        }
    }
    let steps = vec![make_step(
        "exp_eq_same_base",
        input.clone(),
        factored,
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpSameBase,
        },
        Vec::new(),
        StepKind::Transform,
    )];
    finalize_solution(
        input,
        var,
        domain,
        steps,
        kept,
        discarded,
        Completeness::Complete,
    )
}

/// Fallback solver for generalized exponential substitution and common-base equations.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() {
        return Ok(None);
    }
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if let Some(t) = opts.target_var()
        && *t != var
    {
        return Ok(None);
    }
    if !has_var_exp(input, &var) {
        return Ok(None);
    }
    let Some((reduction, guards)) = reduce_exp_equation(input, &var) else {
        return Ok(None);
    };
    match reduction {
        ExpReduction::SingleEq(eq) => Ok(solve_single_reduced(input, eq, var, guards, opts)),
        ExpReduction::MultiBranches {
            u,
            targets,
            factored,
        } => Ok(solve_multi_branches(
            input, u, targets, factored, var, guards, opts,
        )),
        ExpReduction::NoSolution => Ok(None),
    }
}
