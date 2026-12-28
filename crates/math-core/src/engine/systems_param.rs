//! Parametric elimination and exact specialization of the original rows.
use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{split_detail, substitute_parameters};
use super::systems::{Rref, rref, solution_answer};
use super::systems_param_helpers::{ratio, root_guard, split_rational_roots};
use crate::ast::{
    Answer, BaseSet, Condition, Confidence, Constraint, Domain, Expr, MAX_CONDITIONAL_BRANCHES,
    Obligation, RelOp, RuleId, Step, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::algebra_bridge::{Parametric, reduce_system};
use crate::poly::multivar::{Monomial, MultiPoly};
use crate::poly::unipoly::{MAX_POLY_DEGREE, UniPoly};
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
    let answer = symbolic_answer(vars, &reduced, param)?;
    // A residual can vanish at an isolated consistent parameter even
    // when the coefficient rank stays constant.
    let mut roots = Vec::new();
    for p in [&reduced.scale, &reduced.residual] {
        if p.degree().is_some_and(|d| d > 0) {
            roots.extend(split_rational_roots(p)?);
        }
    }
    roots.sort();
    roots.dedup();
    if roots.is_empty() {
        return Ok(Some(conclusion(current, answer)));
    }
    if roots.len().saturating_add(1) > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    let mut branches = Vec::with_capacity(roots.len() + 1);
    let mut guards = Vec::with_capacity(roots.len());
    let mut domain = Domain::real();
    for root in &roots {
        branches.push(exceptional_branch(
            problem, vars, &matrix, &rhs, param, root,
        )?);
        let guard = root_guard(RelOp::Neq, param, root)?;
        domain.insert(Constraint::non_zero(guard.lhs().clone()));
        guards.push(guard);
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
    let mut matrix = vec![vec![UniPoly::zero(); vars.len()]; equations.len()];
    let mut rhs = Vec::with_capacity(equations.len());
    for (row, equation) in equations.iter().enumerate() {
        let Expr::Rel(RelOp::Eq, left, right) = equation else {
            return Ok(None);
        };
        let residual = Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]);
        let Some(poly) = MultiPoly::from_expr(&residual)? else {
            return Ok(None);
        };
        let mut constant = UniPoly::zero();
        for (monomial, coefficient) in poly.terms() {
            let mut selected = None;
            for (var, exponent) in monomial {
                let Some(index) = vars.iter().position(|candidate| candidate == var) else {
                    continue;
                };
                if *exponent != 1 || selected.replace(index).is_some() {
                    return Ok(None);
                }
            }
            let mut reduced = monomial.clone();
            let term = match selected {
                Some(index) => {
                    reduced.remove(&vars[index]);
                    &mut matrix[row][index]
                }
                None => &mut constant,
            };
            *term = term.checked_add(&monomial_unipoly(&reduced, coefficient, param)?)?;
        }
        rhs.push(constant.checked_neg()?);
    }
    Ok(Some((matrix, rhs)))
}
fn monomial_unipoly(
    monomial: &Monomial,
    coefficient: &Rat,
    param: &SymbolId,
) -> Result<UniPoly, Unsupported> {
    let exponent = monomial.get(param).copied().unwrap_or(0);
    if monomial.keys().any(|var| var != param) {
        return Err(Unsupported::OutOfScope("multi_param_system"));
    }
    let degree = usize::try_from(exponent)
        .map_err(|_| Unsupported::OutOfScope("poly_degree_budget_exceeded"))?;
    if degree > MAX_POLY_DEGREE {
        return Err(Unsupported::OutOfScope("poly_degree_budget_exceeded"));
    }
    let mut coeffs = vec![Rat::zero(); degree + 1];
    coeffs[degree] = coefficient.clone();
    UniPoly::from_coeffs(coeffs)
}
fn symbolic_answer(
    vars: &[SymbolId],
    reduced: &Parametric,
    param: &SymbolId,
) -> Result<Answer, Unsupported> {
    if !reduced.residual.is_zero() {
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
fn exceptional_branch(
    problem: &Expr,
    vars: &[SymbolId],
    matrix: &Matrix,
    rhs: &[UniPoly],
    param: &SymbolId,
    root: &Rat,
) -> Result<crate::ast::ConditionalBranch, Unsupported> {
    let count = vars.len();
    let mut rows = Vec::with_capacity(matrix.len());
    for row in 0..matrix.len() {
        let mut values = Vec::with_capacity(count + 1);
        for entry in &matrix[row] {
            values.push(entry.eval_rat(root)?);
        }
        values.push(rhs[row].eval_rat(root)?);
        rows.push(values);
    }
    let reduced: Rref = rref(rows, count)?;
    let answer = if reduced.inconsistent {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        solution_answer(vars, &reduced)?
    };
    let guard = root_guard(RelOp::Eq, param, root)?;
    let condition = Condition::from_guards([guard.clone()]);
    let mut domain = Domain::real();
    domain.insert(Constraint::zero(guard.lhs().clone()));
    Ok(branch(problem, condition, answer, domain))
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
