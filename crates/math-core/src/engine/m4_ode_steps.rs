//! Multi-step textbook traces for first-order ODE classes.
//!
//! Each builder re-derives the class intermediates from the parsed problem and
//! returns only steps whose obligations the compositional verifier can replay.

use crate::ast::{Expr, Obligation, OdeSolution, OdeStepKind, Unsupported};
use crate::canon::canon;

use super::kernels::KernelStep;
use super::m4_ode_first_steps;
use super::m4_ode_support::{derivative, equation, kernel, push_normalize, wrap};
use super::ode::{self, OdeProblem};
use super::ode_first::FirstClass;

/// Distinct rule ids for the individual derivation phases.
const RULE_NORMALIZE: &str = "ode_normalize_standard_form";
const RULE_INTEGRATE: &str = "ode_sep_integrate";
pub(super) const RULE_SOLVE_EXPLICIT: &str = "ode_sep_solve_explicit";

/// Multi-step trace for one first-order class.
pub(super) fn first_trace(
    class: FirstClass,
    problem: &OdeProblem,
    solution: &OdeSolution,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    if problem.separated_integrals.is_some() {
        return separated_trace(class, problem, solution);
    }
    let (x, y) = (&problem.independent, &problem.dependent);
    let Some((a, b)) = ode::derivative_form(&problem.equation, y, x, 1) else {
        return Ok(None);
    };
    let slope = canon(&Expr::mul(vec![
        Expr::int(-1),
        b.clone(),
        Expr::pow(a.clone(), Expr::int(-1)),
    ]))?;
    let rule = class.rule();
    let deriv = derivative(problem);
    let raw = Expr::add(vec![Expr::mul(vec![a.clone(), deriv.clone()]), b.clone()]);
    let mut steps = Vec::new();
    if class != FirstClass::Exact {
        push_normalize(problem, &a, &raw, RULE_NORMALIZE, &mut steps)?;
    }
    let normalized = Expr::add(vec![
        deriv.clone(),
        Expr::mul(vec![Expr::int(-1), slope.clone()]),
    ]);
    let body = match class {
        FirstClass::Separable => {
            m4_ode_first_steps::separable_steps(problem, &slope, deriv, solution, &mut steps)?;
            explain_constant(problem, &a, &slope, &mut steps)?;
            return finish(problem, solution, steps, rule, vec![slope]);
        }
        FirstClass::Linear => {
            m4_ode_first_steps::linear_steps(problem, &a, &b, normalized, &mut steps)?
        }
        FirstClass::Bernoulli => {
            if a == Expr::int(1) {
                m4_ode_first_steps::bernoulli_steps(problem, &b, raw, rule, &mut steps)?
            } else {
                let b_norm = canon(&Expr::mul(vec![Expr::int(-1), slope.clone()]))?;
                m4_ode_first_steps::bernoulli_steps(problem, &b_norm, normalized, rule, &mut steps)?
            }
        }
        FirstClass::Homogeneous => {
            let hom_norm = Expr::add(vec![deriv, Expr::mul(vec![b, Expr::pow(a, Expr::int(-1))])]);
            m4_ode_first_steps::homogeneous_steps(
                problem, &slope, hom_norm, solution, rule, &mut steps,
            )?;
            return finish(problem, solution, steps, rule, vec![slope]);
        }
        FirstClass::Exact => {
            m4_ode_first_steps::exact_steps(problem, &a, &b, &mut steps)?;
            let last = if problem.conditions.is_empty() {
                "kernel_verify_answer"
            } else {
                rule
            };
            return finish(problem, solution, steps, last, vec![]);
        }
    };
    steps.push(integrate_step(problem, body.0, body.1));
    finish(problem, solution, steps, rule, vec![slope])
}

fn explain_constant(
    problem: &OdeProblem,
    a: &Expr,
    slope: &Expr,
    steps: &mut [KernelStep],
) -> Result<(), Unsupported> {
    // Restrict the signed constant and zero check to y' = a y with a nonzero constant.
    let dependent = Expr::Symbol(problem.dependent.clone());
    if problem.conditions.is_empty()
        && ode::rat(a).is_some_and(|r| !r.is_zero())
        && let Some(lift) = steps.last_mut()
        && lift.rule == Some(RULE_SOLVE_EXPLICIT)
        && let Some((rate, rest)) = ode::split_linear(slope, &dependent)
        && ode::is_zero(&rest)
        && ode::rat(&rate).is_some_and(|r| !r.is_zero())
    {
        let constant = Expr::Symbol(super::ode_ivp::constant());
        let exponent = canon(&Expr::mul(vec![rate, constant]))?;
        lift.rule = Some("ode_sep_exponential_family");
        lift.args = vec![exponent, dependent];
    }
    Ok(())
}

fn separated_trace(
    class: FirstClass,
    problem: &OdeProblem,
    solution: &OdeSolution,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    if class != FirstClass::Separable {
        return Ok(None);
    }
    let Some(sep) = &problem.separated_integrals else {
        return Ok(None);
    };
    let Some(mut steps) = super::ode_integral::trace(sep, problem, solution, class.rule())? else {
        return Ok(None);
    };
    for step in &mut steps {
        step.rule = match &step.obligation {
            Obligation::OdeStep {
                kind: OdeStepKind::IntegrateBothSides,
                ..
            } => Some(RULE_INTEGRATE),
            Obligation::OdeStep {
                kind: OdeStepKind::ExpLift,
                ..
            } => Some(RULE_SOLVE_EXPLICIT),
            _ => step.rule,
        };
    }
    finish(problem, solution, steps, class.rule(), Vec::new())
}

/// Adds the terminal `OdeCheck` conclusion for a non-IVP problem.
fn finish(
    problem: &OdeProblem,
    solution: &OdeSolution,
    mut steps: Vec<KernelStep>,
    rule: &'static str,
    args: Vec<Expr>,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    if let Some(first) = steps.first_mut() {
        first.args = args;
    }
    if !problem.conditions.is_empty() {
        // An IVP trace has no terminal `OdeCheck`, so the class anchor must
        // stay on the opening step to keep that rule reachable.
        if steps.iter().all(|step| step.rule != Some(rule))
            && let Some(first) = steps.first_mut()
        {
            first.rule = Some(rule);
        }
        return Ok((!steps.is_empty()).then_some(steps));
    }
    steps.push(kernel(
        rule,
        solution.relation.clone(),
        Obligation::OdeCheck {
            form: solution.form,
        },
    ));
    Ok(Some(steps))
}

pub(super) fn integrate_step(problem: &OdeProblem, left: Expr, right: Expr) -> KernelStep {
    let residual = Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]);
    integrate_relation(problem, equation(residual))
}

pub(super) fn integrate_relation(problem: &OdeProblem, relation: Expr) -> KernelStep {
    kernel(
        RULE_INTEGRATE,
        wrap(problem, relation),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::IntegrateBothSides,
        },
    )
}
