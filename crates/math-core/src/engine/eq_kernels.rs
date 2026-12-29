//! Terminal equation kernels that build root-set, identity and no-solution steps.

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Domain, Expr, InjectiveKind, MethodId, Obligation,
    Root, RootCheckItem, RootVerdict, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;

use super::abs_eq;
use super::alg_eq;
use super::eq_kernels_trans::{exp_injective, final_from, log_injective};
use super::kernels::{KernelOutcome, no_solution, outcome};
use super::log_eq;
use super::m2_radical_steps;
use super::radical_eq;
use super::rational_eq;
use super::transcendental_eq;

pub(crate) use super::eq_kernels_trans::quadratic_exp_solution;

pub(crate) fn clear_denominators(
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = rational_eq::rational_implication(problem, var)? else {
        return Ok(None);
    };
    Ok(Some(outcome(
        after,
        Obligation::ImplicationStep,
        None,
        Vec::new(),
    )))
}

pub(crate) fn raise_both_sides(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match radical_eq::raise_both_sides(problem, var)? {
        radical_eq::Raise::Skip => Ok(None),
        radical_eq::Raise::Implication(after) => {
            let mut result = outcome(after.clone(), Obligation::ImplicationStep, None, Vec::new());
            result.step.substeps = radical_eq::raise_substeps(problem, var, current, &after);
            Ok(Some(result))
        }
        radical_eq::Raise::Injective(after) => Ok(Some(outcome(
            after,
            Obligation::ApplyInjective {
                kind: InjectiveKind::OddRoot,
            },
            None,
            Vec::new(),
        ))),
    }
}

pub(crate) fn higher_poly_injective(
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = alg_eq::higher_poly_injective(problem, var)? else {
        return Ok(None);
    };
    Ok(Some(outcome(
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::OddRoot,
        },
        None,
        Vec::new(),
    )))
}

pub(crate) fn filter_domain_roots(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let guards = final_guards(method, problem, var);
    match method {
        MethodId::RationalEqStandard => rational_final(current, problem, var),
        MethodId::RadicalEqIsolateSquare => radical_final(current, problem, var),
        MethodId::ExponentialEqStandard => Ok(final_from(
            current,
            problem,
            var,
            &guards,
            transcendental_eq::exp_solution,
        )?
        .map(|res| m2_radical_steps::with_reduced_subproof(res, current, var))),
        MethodId::LogarithmicEqStandard => {
            Ok(
                final_from(current, problem, var, &guards, log_eq::log_solution)?
                    .map(|res| m2_radical_steps::with_reduced_subproof(res, current, var)),
            )
        }
        MethodId::AbsoluteEqSplit => {
            final_from(current, problem, var, &guards, abs_eq::abs_solution)
        }
        _ => Ok(None),
    }
}

fn final_guards(method: MethodId, problem: &Expr, var: &SymbolId) -> Vec<Constraint> {
    match method {
        MethodId::RadicalEqIsolateSquare | MethodId::ExponentialEqStandard => {
            radical_eq::expression_guards(problem, var)
        }
        MethodId::LogarithmicEqStandard => log_eq::log_guards(problem, var),
        _ => Vec::new(),
    }
}

pub(crate) fn apply_injective(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match method {
        MethodId::HigherPolyRationalRoots => higher_poly_injective(problem, target),
        MethodId::ExponentialEqStandard => exp_injective(current, problem, var),
        MethodId::LogarithmicEqStandard => log_injective(current, problem, var),
        _ => Ok(None),
    }
}

pub(crate) fn equation_solve_named(
    name: &str,
    _method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match name {
        "higher_poly_solve" => higher_poly_final(problem, current, target),
        "rational_eq_solve" => rational_final(current, problem, var),
        "radical_eq_solve" => radical_final(current, problem, var),
        "exp_eq_solve" => final_from(current, problem, var, &[], transcendental_eq::exp_solution),
        "log_eq_solve" => {
            filter_domain_roots(MethodId::LogarithmicEqStandard, current, problem, target)
        }
        "abs_eq_solve" => final_from(current, problem, var, &[], abs_eq::abs_solution),
        _ => Ok(None),
    }
}

/// A strict affine equation with a closed right side has at most one
/// root, even for an irrational logarithm. Replay checks the witness
/// against the transformed equation. Rational residuals use Sturm.
pub(super) fn filter_completeness(current: &Expr, var: &SymbolId) -> Completeness {
    if let Expr::Rel(crate::ast::RelOp::Eq, left, right) = current {
        if right.free_symbols().is_empty()
            && crate::poly::UniPoly::from_expr(left, var)
                .ok()
                .flatten()
                .is_some_and(|p| p.degree() == Some(1))
        {
            return Completeness::Complete;
        }
        if super::ineq_poly_log_x::linear_in_log(left, right, var).is_some() {
            return Completeness::Complete;
        }
        let (a, b) = log_sum_product_args(left, right, var)
            .unwrap_or_else(|| (left.as_ref().clone(), right.as_ref().clone()));
        let diff = Expr::add(vec![a, Expr::mul(vec![Expr::int(-1), b])]);
        if crate::poly::rational::extract_rational(&diff, var)
            .ok()
            .flatten()
            .is_some()
        {
            return Completeness::Complete;
        }
    }
    Completeness::SoundOnly
}

fn log_sum_product_args(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let mut base: Option<Option<Expr>> = None;
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    collect_engine_log_terms(left, 1, var, &mut base, &mut pos, &mut neg)?;
    collect_engine_log_terms(right, -1, var, &mut base, &mut pos, &mut neg)?;
    base?;
    let prod = |mut items: Vec<Expr>| match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    };
    Some((prod(pos), prod(neg)))
}

fn collect_engine_log_terms(
    expr: &Expr,
    sign: i32,
    var: &SymbolId,
    base: &mut Option<Option<Expr>>,
    pos: &mut Vec<Expr>,
    neg: &mut Vec<Expr>,
) -> Option<()> {
    use crate::ast::FuncKind;
    let push = |arg: &Expr, pos: &mut Vec<Expr>, neg: &mut Vec<Expr>| {
        if sign > 0 {
            pos.push(arg.clone());
        } else {
            neg.push(arg.clone());
        }
    };
    match expr {
        Expr::Add(items) => {
            for item in items {
                collect_engine_log_terms(item, sign, var, base, pos, neg)?;
            }
            Some(())
        }
        Expr::Mul(items)
            if items.len() == 2
                && matches!(&items[0], Expr::Int(v) if *v == crate::num::Int::from_i64(-1)) =>
        {
            collect_engine_log_terms(&items[1], -sign, var, base, pos, neg)
        }
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => {
            if matches!(base, Some(Some(_))) {
                return None;
            }
            *base = Some(None);
            push(&a[0], pos, neg);
            Some(())
        }
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => {
            let ten = Expr::int(10);
            if matches!(base, Some(None)) || matches!(base, Some(Some(b)) if b != &ten) {
                return None;
            }
            *base = Some(Some(ten));
            push(&a[0], pos, neg);
            Some(())
        }
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && !a[1].free_symbols().contains(var) => {
            if matches!(base, Some(None)) || matches!(base, Some(Some(b)) if b != &a[1]) {
                return None;
            }
            *base = Some(Some(a[1].clone()));
            push(&a[0], pos, neg);
            Some(())
        }
        _ => None,
    }
}

fn root_set_outcome(current: &Expr, roots: Vec<Root>, discarded: Vec<Expr>) -> KernelOutcome {
    let obligation = Obligation::DomainFilter {
        discarded: discarded.clone(),
    };
    outcome(
        current.clone(),
        obligation,
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }),
        discarded,
    )
}

/// Builds independently verified root checks against the original equation.
fn root_checks(
    problem: &Expr,
    var: &SymbolId,
    guards: &[Constraint],
    roots: &[Root],
    discarded: &[Expr],
) -> Vec<RootCheckItem> {
    let mut domain = Domain::real();
    for guard in guards {
        domain.insert(guard.clone());
    }
    roots
        .iter()
        .map(|root| &root.expr)
        .chain(discarded)
        .filter_map(|candidate| root_check(problem, var, &domain, candidate))
        .collect()
}

fn root_check(
    problem: &Expr,
    var: &SymbolId,
    domain: &Domain,
    candidate: &Expr,
) -> Option<RootCheckItem> {
    let point = QuadSurd::try_from_expr(&canon(candidate).ok()?)
        .ok()
        .flatten()?;
    if !point.b().is_zero() {
        return None;
    }
    let violated = crate::verify::violated_constraint(domain, problem, var, &point);
    let zero = alg_eq::residual_is_zero(problem, var, candidate)
        .ok()
        .unwrap_or(false);
    let (lhs, rhs) = alg_eq::equation_parts(problem)?;
    let (lhs_eval, rhs_eval) = if violated.is_some() {
        (None, None)
    } else {
        (
            crate::verify::eval_at_point(lhs, var, &point).map(|value| value.to_expr()),
            crate::verify::eval_at_point(rhs, var, &point).map(|value| value.to_expr()),
        )
    };
    let zero = zero || (lhs_eval.is_some() && lhs_eval == rhs_eval);
    let verdict = match (&violated, zero) {
        (Some(_), _) => RootVerdict::DomainViolation,
        (None, true) => RootVerdict::Valid,
        (None, false) if lhs_eval.is_some() && rhs_eval.is_some() => {
            RootVerdict::ExtraneousMismatch
        }
        (None, false) => return None,
    };
    Some(RootCheckItem {
        candidate: candidate.clone(),
        lhs_eval,
        rhs_eval,
        violated_guard: violated,
        verdict,
    })
}

pub(super) fn with_root_checks(
    mut result: KernelOutcome,
    problem: &Expr,
    var: &SymbolId,
    guards: &[Constraint],
    roots: &[Root],
    discarded: &[Expr],
) -> KernelOutcome {
    let checks = root_checks(problem, var, guards, roots, discarded);
    if !checks.is_empty() {
        result.step.detail = Some(StepDetail::RootChecks(checks));
    }
    result
}

pub(crate) fn higher_poly_final(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    Ok(Some(match alg_eq::higher_poly_solution(problem, var)? {
        alg_eq::PolySolution::Roots(roots) => root_set_outcome(current, roots, Vec::new()),
        alg_eq::PolySolution::NoSolution => no_solution(current),
    }))
}

fn rational_final(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let guards: Vec<Constraint> = rational_eq::rational_guards(problem, var)?
        .into_iter()
        .map(Constraint::non_zero)
        .collect();
    Ok(Some(match rational_eq::rational_solution(problem, var)? {
        rational_eq::RationalSolution::Identity(domain) => outcome(
            current.clone(),
            Obligation::IdentityProof,
            Some(Answer::Identity(domain)),
            Vec::new(),
        ),
        rational_eq::RationalSolution::Filtered { kept, discarded } if kept.is_empty() => {
            let result = outcome(
                current.clone(),
                Obligation::NoSolutionProof,
                Some(Answer::NoSolution {
                    base_set: BaseSet::Real,
                }),
                discarded.clone(),
            );
            let result = with_root_checks(result, problem, var, &guards, &[], &discarded);
            m2_radical_steps::with_reduced_subproof(result, current, var)
        }
        rational_eq::RationalSolution::Filtered { kept, discarded } => {
            let result = with_root_checks(
                root_set_outcome(current, kept.clone(), discarded.clone()),
                problem,
                var,
                &guards,
                &kept,
                &discarded,
            );
            m2_radical_steps::with_reduced_subproof(result, current, var)
        }
    }))
}

fn radical_final(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let guards = radical_eq::expression_guards(problem, var);
    let solution = radical_eq::radical_solution(problem, var)?;
    let result = if solution.kept.is_empty() {
        let result = outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            solution.discarded.clone(),
        );
        with_root_checks(result, problem, var, &guards, &[], &solution.discarded)
    } else {
        with_root_checks(
            root_set_outcome(current, solution.kept.clone(), solution.discarded.clone()),
            problem,
            var,
            &guards,
            &solution.kept,
            &solution.discarded,
        )
    };
    Ok(Some(m2_radical_steps::with_reduced_subproof(
        result, current, var,
    )))
}
