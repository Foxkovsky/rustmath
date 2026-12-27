//! ODE classification, dispatch, and shared exact-expression helpers.

use crate::ast::{
    Answer, Constraint, Expr, MethodId, Obligation, OdeForm, OdeSolution, OdeStepKind, Opts,
    PhaseId, StepDetail, SymbolId, Unsupported,
};
use crate::canon::eval::{as_rat, rat_to_expr};

use super::classifier::{Classification, ProblemKind};
use super::kernels::{KernelOutcome, KernelStep, outcome};
use super::{
    m4_ode_second_steps, m4_ode_steps, m4_ode_support, ode_cauchy_euler, ode_first, ode_higher,
    ode_ivp, ode_order_reduce, ode_second, ode_variation,
};

pub(super) use super::ode_classify::{
    OdeProblem, analyze, contains_symbol, derivative_form, is_zero, linear_form, number, rat,
    residual, split_linear, substitute,
};

#[path = "ode_primitives.rs"]
mod primitives;
#[path = "ode_reduction.rs"]
mod reduction;

fn is_ode_method(method: MethodId) -> bool {
    matches!(method, MethodId::OdeFirstOrder | MethodId::OdeSecondOrder)
}

/// Returns the ordered phases for the ODE methods.
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    is_ode_method(method).then_some(&[
        PhaseId::OdeSolveGeneral,
        PhaseId::OdeApplyIvp,
        PhaseId::VerifyAnswer,
    ])
}

/// Routes a detected ODE relation or system to its method.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let problem = match analyze(input) {
        Ok(Some(problem)) => problem,
        Ok(None) => return None,
        Err(error) => return Some(Err(error)),
    };
    if super::ode_ivp_solve::initial_at_pole(&problem) {
        return Some(Err(Unsupported::OutOfScope("ode_initial_point_undefined")));
    }
    if opts.deriv_order().is_some() {
        return Some(Err(Unsupported::OutOfScope("ode_deriv_order_conflict")));
    }
    if opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("area_m4_conflict")));
    }
    if let Some(method) = opts.method()
        && method != problem.method
    {
        return Some(Err(Unsupported::OutOfScope("method_problem_mismatch")));
    }
    Some(Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::M4Direct(problem.method),
        target_vars: Vec::new(),
        target: None,
    }))
}

/// Dispatches the ODE plan phases.
pub(super) fn phase(
    phase: PhaseId,
    method: MethodId,
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !is_ode_method(method) {
        return Ok(None);
    }
    let Some(parsed) = analyze(problem)? else {
        return Ok(None);
    };
    match phase {
        PhaseId::OdeSolveGeneral => general_auto(&parsed),
        PhaseId::OdeApplyIvp => apply_ivp(&parsed, current),
        _ => Ok(None),
    }
}

/// Dispatches one named YAML ODE kernel to its exact textbook class.
pub(super) fn named_kernel(
    name: &str,
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !name.starts_with("ode_") {
        return Ok(None);
    }
    if name == "ode_system_2x2" {
        return super::ode_system::solve(problem);
    }
    let Some(parsed) = analyze(problem)? else {
        return Ok(None);
    };
    match name {
        "ode_apply_ivp" => apply_ivp(&parsed, current),
        "ode_second_const_coeff" => second_general(&parsed),
        "ode_cauchy_euler" => {
            if parsed.order == 2 {
                extended_general(&parsed)
            } else {
                Ok(None)
            }
        }
        "ode_higher_order" => {
            if parsed.order >= 3 {
                extended_general(&parsed)
            } else {
                Ok(None)
            }
        }
        "ode_first_separable" => first_named(&parsed, ode_first::FirstClass::Separable),
        "ode_first_linear" => first_named(&parsed, ode_first::FirstClass::Linear),
        "ode_first_bernoulli" => first_named(&parsed, ode_first::FirstClass::Bernoulli),
        "ode_first_homogeneous" => first_named(&parsed, ode_first::FirstClass::Homogeneous),
        "ode_first_exact" => first_named(&parsed, ode_first::FirstClass::Exact),
        _ => Ok(None),
    }
}

#[path = "ode_potential.rs"]
mod potential;
fn first_named(
    parsed: &OdeProblem,
    class: ode_first::FirstClass,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.order != 1 {
        return Ok(None);
    }
    if class == ode_first::FirstClass::Separable
        && let Some(trace) = potential::solve(parsed)
    {
        return Ok(Some(trace));
    }
    if class == ode_first::FirstClass::Separable
        && let Some(trace) = reduction::regular(parsed)
    {
        return Ok(Some(trace));
    }
    if class == ode_first::FirstClass::Separable
        && let Some(trace) = reduction::exponential(parsed)
    {
        return Ok(Some(trace));
    }
    let Some(solution) = ode_first::solve_class(class, parsed)? else {
        return Ok(None);
    };
    first_outcome(parsed, class, solution)
}

fn first_outcome(
    parsed: &OdeProblem,
    class: ode_first::FirstClass,
    solution: OdeSolution,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if solution.form == OdeForm::Implicit
        && !parsed.conditions.is_empty()
        && let Some(result) = reduction::reduce(parsed)
    {
        return Ok(Some(result));
    }
    match m4_ode_steps::first_trace(class, parsed, &solution) {
        Ok(Some(steps)) => Ok(assemble(steps, parsed, solution)),
        Ok(None) | Err(Unsupported::OutOfScope("ode_step_trace")) => {
            if solution.form == OdeForm::Implicit
                && let Some(result) = reduction::reduce(parsed)
            {
                return Ok(Some(result));
            }
            let rule = if class == ode_first::FirstClass::Exact {
                "ode_linear_integrating_factor"
            } else {
                class.rule()
            };
            Ok(single_check(parsed, solution).map(|mut r| {
                r.step.rule = Some(rule);
                r
            }))
        }
        Err(error) => Err(error),
    }
}

/// Falls back to one verified terminal step when a trace cannot be built.
fn single_check(parsed: &OdeProblem, solution: OdeSolution) -> Option<KernelOutcome> {
    if !parsed.conditions.is_empty() {
        return None;
    }
    let guards = first_guards(parsed, &solution, &[]);
    let form = solution.form;
    let rel = solution.relation.clone();
    let mut result = outcome(
        rel,
        Obligation::OdeCheck { form },
        Some(Answer::Ode(solution)),
        Vec::new(),
    );
    if let Expr::Rel(crate::ast::RelOp::Eq, left, value) = &result.step.after {
        if **left == Expr::Symbol(parsed.dependent.clone()) && value.node_count() <= 96 {
            let rows = super::deriv_rules::derivative_rows(
                value,
                &parsed.independent,
                usize::from(parsed.order),
            );
            if !rows.is_empty() {
                result.step.detail = Some(StepDetail::Calculations(rows));
            }
        }
        if result.step.detail.is_none() && parsed.order == 1 {
            let sym = if parsed.equation.free_symbols().contains(&SymbolId::new("F")) {
                "Phi"
            } else {
                "F"
            };
            result.step.detail = Some(super::m4_complex_steps::labelled_calculation(
                sym,
                left.as_ref().clone(),
            ));
        }
    }
    result.guards = guards;
    Some(result)
}

fn second_general(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.order != 2 {
        return Ok(None);
    }
    let Some(solution) = ode_second::solve(parsed)? else {
        return Ok(None);
    };
    let steps = match m4_ode_second_steps::second_trace(parsed, &solution)? {
        Some(steps) => steps,
        None => return Ok(single_check(parsed, solution)),
    };
    Ok(assemble(steps, parsed, solution))
}

fn general_auto(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(trace) = potential::solve(parsed) {
        return Ok(Some(trace));
    }
    if let Some(trace) = reduction::regular(parsed) {
        return Ok(Some(trace));
    }
    match parsed.order {
        1 => {
            let Some((class, solution)) = ode_first::solve(parsed)? else {
                return Ok(reduction::reduce(parsed));
            };
            first_outcome(parsed, class, solution)
        }
        2 => match second_general(parsed)? {
            Some(outcome) => Ok(Some(outcome)),
            None => extended_general(parsed),
        },
        3..=4 => extended_general(parsed),
        _ => Ok(None),
    }
}

fn extended_general(parsed: &OdeProblem) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.order >= 3 {
        if let Some(solution) = ode_higher::solve_higher(parsed)? {
            return Ok(single_check(parsed, solution));
        }
        if let Some(solution) = ode_order_reduce::solve(parsed)? {
            return Ok(single_check(parsed, solution).map(|mut r| {
                r.step.rule = Some("ode_higher_order");
                r
            }));
        }
        return Ok(None);
    }
    if let Some(solution) = ode_cauchy_euler::solve(parsed)? {
        return Ok(single_check(parsed, solution));
    }
    if let Some(solution) = ode_order_reduce::solve(parsed)? {
        return Ok(single_check(parsed, solution).map(|mut r| {
            r.step.rule = Some("ode_second_general");
            r
        }));
    }
    if let Some(ode_variation::Variation { solution, steps }) = ode_variation::variation(parsed)? {
        if !steps.is_empty() {
            return Ok(assemble(steps, parsed, solution));
        }
        let mut result = single_check(parsed, solution);
        if let Some(out) = &mut result {
            out.step.rule = Some("ode_second_const_coeff");
        }
        return Ok(result);
    }
    Ok(None)
}

fn assemble(
    steps: Vec<KernelStep>,
    parsed: &OdeProblem,
    solution: OdeSolution,
) -> Option<KernelOutcome> {
    let mut steps = steps;
    if steps.is_empty() {
        return None;
    }
    let mut guards =
        if solution.excluded_values.is_empty() && solution.singular_solutions.is_empty() {
            Vec::new()
        } else {
            steps.iter().filter_map(separator_guard).collect::<Vec<_>>()
        };
    guards.extend(first_guards(parsed, &solution, &steps));
    if let Some(sep) = &parsed.separated_integrals {
        guards.extend(super::ode_integral::guards(sep));
    }
    let answer = parsed
        .conditions
        .is_empty()
        .then_some(Answer::Ode(solution));
    let mut iter = steps.drain(..);
    let step = iter.next()?;
    let extra_steps = iter.map(|step| (step.rule, step)).collect();
    Some(KernelOutcome {
        step,
        answer,
        guards,
        extra_steps,
    })
}

fn first_guards(
    parsed: &OdeProblem,
    solution: &OdeSolution,
    steps: &[KernelStep],
) -> Vec<Constraint> {
    if parsed.order != 1 && !ode_variation::radical(&parsed.equation) {
        return Vec::new();
    }
    let mut guards = std::collections::BTreeSet::new();
    super::functions_domain::collect_domain(&parsed.equation, &mut guards);
    if parsed.conditions.is_empty() || solution.constants.is_empty() {
        super::functions_domain::collect_domain(&solution.relation, &mut guards);
    }
    if solution.completeness == crate::ast::Completeness::Complete {
        for step in steps {
            super::functions_domain::collect_domain(&step.after, &mut guards);
        }
    }
    guards.into_iter().map(normalize_guard).collect()
}

fn normalize_guard(guard: Constraint) -> Constraint {
    match &guard {
        Constraint::Positive(Expr::Func(crate::ast::FuncKind::Abs, a)) if a.len() == 1 => {
            Constraint::NonZero(a[0].clone())
        }
        _ => guard,
    }
}

fn separator_guard(step: &KernelStep) -> Option<Constraint> {
    if let Obligation::OdeStep {
        kind: OdeStepKind::Separate { divisor },
        ..
    } = &step.obligation
    {
        m4_ode_support::separator_guard(divisor)
    } else {
        None
    }
}

fn apply_ivp(parsed: &OdeProblem, current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if parsed.conditions.is_empty() {
        return Ok(None);
    }
    let Some(solution) = general_solution(parsed)? else {
        return Ok(None);
    };
    if solution.form == OdeForm::Implicit {
        return Ok(Some(ode_first::ext::implicit_ivp_outcome(
            &solution,
            parsed,
            first_guards,
        )?));
    }
    let Some(particular) = ode_ivp::apply(&solution, parsed) else {
        return Ok(None);
    };
    let guards = first_guards(parsed, &particular, &[]);
    let proof = m4_ode_support::ivp_proof(parsed, current, &solution, &particular, &guards);
    let mut result = outcome(
        particular.relation.clone(),
        Obligation::OdeCheck {
            form: OdeForm::Particular,
        },
        Some(Answer::Ode(particular)),
        Vec::new(),
    );
    result.guards = guards;
    result.step.rule = Some("ode_apply_ivp");
    result.step.detail = Some(StepDetail::SubProof(Box::new(proof)));
    Ok(Some(result))
}

fn general_solution(parsed: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    match parsed.order {
        1 => Ok(ode_first::solve(parsed)?.map(|(_, solution)| solution)),
        2 => {
            if let Some(solution) = ode_second::solve(parsed)? {
                return Ok(Some(solution));
            }
            if let Some(solution) = ode_cauchy_euler::solve(parsed)? {
                return Ok(Some(solution));
            }
            if let Some(solution) = ode_order_reduce::solve(parsed)? {
                return Ok(Some(solution));
            }
            Ok(ode_variation::variation(parsed)?.map(|v| v.solution))
        }
        3..=4 => match ode_higher::solve_higher(parsed)? {
            Some(solution) => Ok(Some(solution)),
            None => ode_order_reduce::solve(parsed),
        },
        _ => Ok(None),
    }
}

/// Splits `expr = k * symbol^n + rest` for a rational `n`.
/// Solves `expr = 0` for `symbol` when it is linear or a single power.
pub(super) fn solve_for_symbol(expr: &Expr, symbol: &SymbolId) -> Option<Expr> {
    let marker = Expr::Symbol(symbol.clone());
    if let Some((a, b)) = split_linear(expr, &marker)
        && !is_zero(&a)
        && !contains_symbol(&a, symbol)
        && let Some(value) = as_rat(&a)
    {
        if is_zero(&b) {
            return Some(Expr::int(0));
        }
        let numerator = Expr::mul(vec![Expr::int(-1), b]);
        let inverse = value.checked_recip().ok()?;
        return Some(Expr::mul(vec![rat_to_expr(&inverse), numerator]));
    }
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    for (index, item) in items.iter().enumerate() {
        let Some((coefficient, power)) = ode_ivp::split_power(item, symbol) else {
            continue;
        };
        if power.is_zero() || is_zero(&coefficient) {
            continue;
        }
        let rest_terms = items
            .iter()
            .enumerate()
            .filter(|(other, _)| *other != index)
            .map(|(_, value)| value.clone())
            .collect::<Vec<_>>();
        let rest = if rest_terms.is_empty() {
            Expr::int(0)
        } else {
            Expr::add(rest_terms)
        };
        if is_zero(&rest) {
            return Some(Expr::int(0));
        }
        let rhs = Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(coefficient, Expr::int(-1)),
            rest,
        ]);
        return Some(Expr::pow(rhs, number(&power.checked_recip().ok()?)));
    }
    None
}
