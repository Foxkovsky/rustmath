//! Parametric elimination and exact specialization of the original rows.
use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{split_detail, substitute_parameters};
use super::systems_param_helpers::{ratio, root_guard};
use crate::ast::{
    Answer, BaseSet, Condition, Confidence, Constraint, Domain, Expr, Guard,
    MAX_CONDITIONAL_BRANCHES, Obligation, RelOp, RuleId, Step, SymbolId, Unsupported,
};
use crate::poly::algebra_bridge::{Parametric, reduce_system};
use crate::poly::{MultiPoly, UniPoly};
type Matrix = Vec<Vec<UniPoly>>;
#[path = "systems_rank.rs"]
pub(super) mod rank;
/// Solves a linear system by exact case analysis before clearing parameter denominators.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(mut out) = solve_cases(current, problem, vars)? else {
        return Ok(None);
    };
    if vars.len() == 2
        && matches!(problem,Expr::System(rows) if rows.len()==2)
        && matches!(out.answer, Some(Answer::Conditional { .. }))
    {
        let Some(matrix) = rank::preparation(current, vars) else {
            return Ok(None);
        };
        out.step.after = matrix.after.clone();
        let split = std::mem::replace(&mut out.step, matrix);
        out.extra_steps.push((None, split));
    }
    Ok(Some(out))
}

fn solve_cases(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let params = problem
        .free_symbols()
        .into_iter()
        .filter(|symbol| !vars.contains(symbol))
        .collect::<Vec<_>>();
    let required = super::real_domain::intrinsic_domain(problem);
    if super::systems_param_cramer::trig_linear(problem, vars) {
        return super::systems_param_cramer::solve(problem, vars);
    }
    if params.len() > 1 || !required.constraints.is_empty() {
        if super::alg_systems_v43_recip::reciprocal_pair(problem, vars) {
            // Keep the branch container even for a single parameter stratum:
            // a free coordinate can have a smaller domain than the input.
            let Some(branches) = rank::split(problem, vars, rank::Coordinates::Reciprocal) else {
                return Ok(None);
            };
            let mut outcome = cases(current, branches);
            outcome.guards = required.constraints.into_iter().collect();
            return Ok(Some(outcome));
        }
        if let Some(branches) = rank::split(problem, vars, rank::Coordinates::Direct) {
            let mut outcome = if let [branch] = branches.as_slice()
                && branch.condition.is_empty()
            {
                // Keep the worked Cramer calculation when it adds no
                // hypotheses. A singular matrix may have a single answer too.
                if vars.len() == 2
                    && matches!(&*branch.answer, Answer::SystemSolution{free_vars,..} if free_vars.is_empty())
                    && let Ok(Some(out)) = super::systems_param_cramer::solve(problem, vars)
                    && out.guards.is_empty()
                {
                    return Ok(Some(out));
                }
                conclusion(current, (*branch.answer).clone())
            } else {
                cases(current, branches)
            };
            outcome.guards = required.constraints.into_iter().collect();
            return Ok(Some(outcome));
        }
        // Never replace an exhausted two-row proof with a solution that
        // silently excludes a zero determinant.
        if vars.len() == 2
            && matches!(problem,Expr::System(eqs) if eqs.len()==2
            && eqs.iter().all(|e|super::systems_param_cramer::param_rational_linear(e,vars)))
        {
            return Ok(None);
        }
    }
    if params.len() > 1 {
        return super::systems_param_cramer::solve(problem, vars);
    }
    let [param] = params.as_slice() else {
        return Ok(None);
    };
    single_parameter(current, problem, vars, param)
}

fn single_parameter(
    current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
    param: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((matrix, rhs)) = extract(problem, vars, param)? else {
        return Ok(None);
    };
    let reduced = reduce_system(&matrix, &rhs).map_err(|e| match e {
        Unsupported::OutOfScope("polynomial_degree_exceeded") => {
            Unsupported::OutOfScope("det_irreducible_over_q")
        }
        _ => e,
    })?;
    let answer = symbolic_answer(vars, &reduced.regular, param)?;
    let exceptions = reduced.exceptions;
    if exceptions.is_empty() {
        return Ok(Some(conclusion(current, answer)));
    }
    if exceptions.len() + 1 > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    let mut branches = Vec::with_capacity(exceptions.len() + 1);
    let mut guards = Vec::with_capacity(exceptions.len());
    let mut domain = Domain::real();
    for (p, fiber) in exceptions {
        let factor = crate::canon::canon(&p.to_expr(param))?;
        let mut point = Domain::real();
        point.insert(Constraint::zero(factor.clone()));
        let condition = Condition::from_guards([Guard::zero(factor.clone())]);
        branches.push(branch(
            problem,
            condition,
            symbolic_answer(vars, &fiber, param)?,
            point,
        ));
        domain.insert(Constraint::non_zero(factor.clone()));
        guards.push(Guard::non_zero(factor));
    }
    branches.push(branch(
        problem,
        Condition::from_guards(guards),
        answer,
        domain,
    ));
    branches.sort_by(|a, b| a.condition.cmp(&b.condition));
    Ok(Some(cases(current, branches)))
}
pub(super) fn cases(current: &Expr, branches: Vec<crate::ast::ConditionalBranch>) -> KernelOutcome {
    KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation: Obligation::ParametricCaseSplit,
            args: Vec::new(),
            kind: Step::default_kind_for(&Obligation::ParametricCaseSplit),
            rule: None,
            detail: Some(split_detail(&branches)),
            substeps: Vec::new(),
        },
        answer: Some(Answer::Conditional { branches }),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }
}
fn proof(answer: &Answer) -> Obligation {
    if matches!(answer, Answer::NoSolution { .. }) {
        Obligation::NoSolutionProof
    } else {
        Obligation::SystemSubstitution
    }
}
fn conclusion(current: &Expr, answer: Answer) -> KernelOutcome {
    let after = answer_system(&answer).unwrap_or_else(|| current.clone());
    let obligation = proof(&answer);
    KernelOutcome {
        step: KernelStep {
            after,
            kind: Step::default_kind_for(&obligation),
            obligation,
            args: Vec::new(),
            rule: None,
            detail: None,
            substeps: Vec::new(),
        },
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }
}
pub(super) fn answer_system(answer: &Answer) -> Option<Expr> {
    let Answer::SystemSolution { assignments, .. } = answer else {
        return None;
    };
    Some(Expr::system(
        assignments
            .iter()
            .map(|(var, value)| Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), value.clone()))
            .collect(),
    ))
}

fn extract(
    problem: &Expr,
    vars: &[SymbolId],
    param: &SymbolId,
) -> Result<Option<(Matrix, Vec<UniPoly>)>, Unsupported> {
    let Expr::System(equations) = problem else {
        return Ok(None);
    };
    let univariate = |p: &MultiPoly| {
        UniPoly::from_expr(&p.to_expr(), param)?
            .ok_or(Unsupported::OutOfScope("expected_univariate_coefficient"))
    };
    let mut matrix = Vec::with_capacity(equations.len());
    let mut rhs = Vec::with_capacity(equations.len());
    for eq in equations {
        let Some(residual) = super::poly_extract::equation_residual(eq) else {
            return Ok(None);
        };
        let Some(p) = MultiPoly::from_expr(&residual)? else {
            return Ok(None);
        };
        let Some((row, c)) = super::systems_param_cramer::affine_row(p, vars) else {
            return Ok(None);
        };
        matrix.push(row.iter().map(univariate).collect::<Result<_, _>>()?);
        rhs.push(univariate(&c)?);
    }
    Ok(Some((matrix, rhs)))
}

fn symbolic_answer(
    vars: &[SymbolId],
    reduced: &Parametric,
    param: &SymbolId,
) -> Result<Answer, Unsupported> {
    if reduced.inconsistent {
        return Ok(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    }
    super::systems::render_solution(vars, &reduced.pivots, |r, c| {
        let p = &reduced.rows[r][c];
        if p.is_zero() {
            return Ok(None);
        }
        let numerator = if c == vars.len() {
            p.clone()
        } else {
            p.checked_neg()?
        };
        ratio(&numerator, &reduced.scale, param).map(Some)
    })
}

pub(super) fn branch(
    problem: &Expr,
    condition: Condition,
    answer: Answer,
    domain: Domain,
) -> crate::ast::ConditionalBranch {
    let rule = answer.system_case_rule(false);
    case_with_rule(problem, condition, answer, domain, rule)
}
fn case_with_rule(
    problem: &Expr,
    condition: Condition,
    answer: Answer,
    domain: Domain,
    rule: &'static str,
) -> crate::ast::ConditionalBranch {
    let obligation = proof(&answer);
    let kind = Step::default_kind_for(&obligation);
    let substituted = substitute_parameters(problem, &condition);
    let after = answer_system(&answer).unwrap_or_else(|| substituted.clone());
    let step = Step {
        rule: RuleId::new(rule),
        before: substituted,
        after,
        obligation,
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind,
        detail: None,
        substeps: Vec::new(),
    };
    crate::ast::ConditionalBranch::new(condition, vec![step], answer, domain, Confidence::Proved)
}
