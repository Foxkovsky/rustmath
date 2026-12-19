//! Class derivations for first-order ODE traces.
//!
//! Every helper re-derives the class intermediates from the parsed problem and
//! returns only steps whose obligations the compositional verifier can replay.

use crate::ast::{
    Expr, FuncKind, Obligation, OdeSolution, OdeStepKind, RelOp, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::integrate;
use super::kernels::KernelStep;
use super::m4_ode_steps::{RULE_SOLVE_EXPLICIT, integrate_relation, integrate_step};
use super::m4_ode_support::{
    equation, homogeneous_difference, integrating_factor_pair, kernel, kernel_with_detail,
    linear_parameters, log_without_abs, separator_guard, wrap,
};
use super::ode::{self, OdeProblem};
use super::ode_first;
use super::ode_first_exact::{bernoulli_form, exact_potential};
use super::ode_ivp;

const RULE_SEPARATE: &str = "ode_sep_separate";
const RULE_INTEGRATING_FACTOR: &str = "ode_linear_integrating_factor";

fn ode_step(problem: &OdeProblem, kind: OdeStepKind) -> Obligation {
    Obligation::OdeStep {
        dependent: problem.dependent.clone(),
        independent: problem.independent.clone(),
        kind,
    }
}

pub(super) fn separable_steps(
    problem: &OdeProblem,
    slope: &Expr,
    deriv: Expr,
    solution: &OdeSolution,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some((f, g)) = ode_first::separate(slope, &problem.independent, &problem.dependent) else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let f = canon(&f)?;
    let g = ode_ivp::flatten_negative_powers(&canon(&g)?);
    let raw_inv = Expr::pow(g.clone(), Expr::int(-1));
    let inv_g = if matches!(&g, Expr::Pow(_, _))
        || matches!(&g, Expr::Mul(items) if items.iter().any(|i| matches!(i, Expr::Pow(_, _))))
    {
        canon(&ode_ivp::flatten_negative_powers(&raw_inv))?
    } else {
        raw_inv
    };
    let separated = Expr::add(vec![
        Expr::mul(vec![deriv, inv_g.clone()]),
        Expr::mul(vec![Expr::int(-1), f.clone()]),
    ]);
    if g != Expr::int(1) {
        let guard_detail = separator_guard_detail(solution, &g);
        steps.push(kernel_with_detail(
            RULE_SEPARATE,
            wrap(problem, equation(separated)),
            ode_step(problem, OdeStepKind::Separate { divisor: g }),
            guard_detail,
        ));
    }
    let left_eval = integrate::basic(&inv_g, &problem.dependent, 0)?;
    let right_eval = integrate::basic(&f, &problem.independent, 0)?;
    if let (Some(lhs), Some(rhs)) = (left_eval, right_eval) {
        let rhs_with_c = Expr::add(vec![rhs, Expr::Symbol(ode_ivp::constant())]);
        let integrated = Expr::rel(RelOp::Eq, lhs.clone(), rhs_with_c);
        steps.push(integrate_relation(problem, integrated));
        if solution.form == crate::ast::OdeForm::Explicit && has_dep_ln(&lhs, &problem.dependent) {
            steps.push(kernel(
                RULE_SOLVE_EXPLICIT,
                wrap(problem, solution.relation.clone()),
                ode_step(problem, OdeStepKind::ExpLift),
            ));
        }
        return Ok(());
    }
    let left = Expr::integral(inv_g, Some(problem.dependent.clone()), None);
    let right = Expr::add(vec![
        Expr::integral(f, Some(problem.independent.clone()), None),
        Expr::Symbol(ode_ivp::constant()),
    ]);
    steps.push(integrate_step(problem, left, right));
    Ok(())
}

fn separator_guard_detail(solution: &OdeSolution, g: &Expr) -> Option<StepDetail> {
    if !solution.excluded_values.is_empty() || !solution.singular_solutions.is_empty() {
        return None;
    }
    let constraint = separator_guard(g)?;
    Some(StepDetail::DomainGuards(vec![
        crate::ast::DomainGuardItem {
            constraint,
            simplified: Vec::new(),
        },
    ]))
}

fn has_dep_ln(expr: &Expr, dep: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && args[0].free_symbols().contains(dep)
    ) || expr.any_child(|child| has_dep_ln(child, dep))
}

pub(super) fn linear_steps(
    problem: &OdeProblem,
    a: &Expr,
    b: &Expr,
    normalized: Expr,
    steps: &mut Vec<KernelStep>,
) -> Result<(Expr, Expr), Unsupported> {
    let Some((p, q)) = linear_parameters(a, b, problem)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let Some(integral_p) = integrate::basic(&p, &problem.independent, 0)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let (mu, _) = integrating_factor_pair(&integral_p, &problem.independent)?;
    steps.push(kernel(
        RULE_INTEGRATING_FACTOR,
        wrap(problem, equation(Expr::mul(vec![mu.clone(), normalized]))),
        ode_step(problem, OdeStepKind::IntegratingFactor { mu: mu.clone() }),
    ));
    let left = Expr::mul(vec![mu.clone(), Expr::Symbol(problem.dependent.clone())]);
    let raw_integrand = Expr::mul(vec![mu.clone(), q]);
    let integrand = if contains_exp(&mu) {
        ode_ivp::normalize_product(&raw_integrand)
    } else {
        ode_ivp::normalize_product(&crate::canon::canon_expand(&raw_integrand)?)
    };
    let rhs_eval = match integrate::basic(&integrand, &problem.independent, 0)? {
        Some(eval) => Some(eval),
        None => {
            let expanded = canon(&ode_ivp::expand_double_sin(
                &integrand,
                &problem.independent,
            ))?;
            if expanded != integrand {
                integrate::basic(&expanded, &problem.independent, 0)?
            } else {
                None
            }
        }
    };
    let rhs_core = match rhs_eval {
        Some(eval) => log_without_abs(&eval, &problem.independent),
        None => Expr::integral(integrand, Some(problem.independent.clone()), None),
    };
    let right = Expr::add(vec![rhs_core, Expr::Symbol(ode_ivp::constant())]);
    Ok((left, right))
}

fn contains_exp(expr: &Expr) -> bool {
    matches!(expr, Expr::Pow(base, _) if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)))
        || expr.any_child(contains_exp)
}

pub(super) fn bernoulli_steps(
    problem: &OdeProblem,
    b: &Expr,
    raw: Expr,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(Expr, Expr), Unsupported> {
    let Some((p, q, power)) = bernoulli_form(b, &problem.dependent)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let Some(factor) = Rat::one().checked_sub(&power).ok() else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    if factor.is_zero() {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    }
    let p_linear = Expr::mul(vec![ode::number(&factor), p]);
    let Some(integral) = integrate::basic(&p_linear, &problem.independent, 0)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let (mu, _) = integrating_factor_pair(&integral, &problem.independent)?;
    let scale = Expr::mul(vec![
        mu.clone(),
        ode::number(&factor),
        Expr::pow(
            Expr::Symbol(problem.dependent.clone()),
            ode::number(&power.neg_val()),
        ),
    ]);
    steps.push(kernel(
        rule,
        wrap(problem, equation(Expr::mul(vec![scale.clone(), raw]))),
        ode_step(problem, OdeStepKind::Algebraic { scale: Some(scale) }),
    ));
    let left = Expr::mul(vec![
        mu.clone(),
        Expr::pow(
            Expr::Symbol(problem.dependent.clone()),
            ode::number(&factor),
        ),
    ]);
    let forcing =
        ode_ivp::normalize_product(&Expr::mul(vec![Expr::int(-1), mu, ode::number(&factor), q]));
    let rhs_core = match integrate::basic(&forcing, &problem.independent, 0)? {
        Some(eval) => log_without_abs(&eval, &problem.independent),
        None => Expr::integral(forcing, Some(problem.independent.clone()), None),
    };
    let right = Expr::add(vec![rhs_core, Expr::Symbol(ode_ivp::constant())]);
    Ok((left, right))
}

pub(super) fn homogeneous_steps(
    problem: &OdeProblem,
    slope: &Expr,
    normalized: Expr,
    solution: &OdeSolution,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some(difference) = homogeneous_difference(slope, problem)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let ratio = Expr::mul(vec![
        Expr::Symbol(problem.dependent.clone()),
        Expr::pow(Expr::Symbol(problem.independent.clone()), Expr::int(-1)),
    ]);
    let denominator = Expr::mul(vec![
        Expr::Symbol(problem.independent.clone()),
        ode::substitute(&difference, &SymbolId::new("u"), &ratio),
    ]);
    let scale = Expr::pow(denominator, Expr::int(-1));
    steps.push(kernel(
        rule,
        wrap(
            problem,
            equation(Expr::mul(vec![scale.clone(), normalized])),
        ),
        ode_step(problem, OdeStepKind::Algebraic { scale: Some(scale) }),
    ));
    steps.push(integrate_relation(
        problem,
        log_without_abs(&solution.relation, &problem.independent),
    ));
    Ok(())
}

pub(super) fn exact_steps(
    problem: &OdeProblem,
    a: &Expr,
    b: &Expr,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some(potential) = exact_potential(a, b, problem)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let lhs = log_without_abs(
        &log_without_abs(&potential, &problem.independent),
        &problem.dependent,
    );
    let mut step = if problem.conditions.is_empty() {
        kernel(
            "ode_first_exact",
            equation(Expr::deriv(
                lhs.clone(),
                Some(problem.independent.clone()),
                1,
            )),
            ode_step(problem, OdeStepKind::IntegratingFactor { mu: Expr::int(1) }),
        )
    } else {
        integrate_relation(
            problem,
            Expr::rel(RelOp::Eq, lhs.clone(), Expr::Symbol(ode_ivp::constant())),
        )
    };
    let mut rows = super::deriv_rules::derivative_rows(b, &problem.dependent, 1);
    rows.extend(super::deriv_rules::derivative_rows(
        a,
        &problem.independent,
        1,
    ));
    rows.extend(super::deriv_rules::derivative_rows(
        &potential,
        &problem.dependent,
        1,
    ));
    if !rows.is_empty() {
        step.detail = Some(StepDetail::Calculations(rows));
    }
    steps.push(step);
    if problem.conditions.is_empty() {
        let residual = Expr::add(vec![
            lhs,
            Expr::mul(vec![Expr::int(-1), Expr::Symbol(ode_ivp::constant())]),
        ]);
        steps.push(integrate_relation(problem, equation(residual)));
    }
    Ok(())
}
