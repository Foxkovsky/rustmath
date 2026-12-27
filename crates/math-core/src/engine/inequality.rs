//! Linear, polynomial and rational inequality kernels.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, MethodId, Obligation, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::{RationalForm, extract_rational};
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{finish, flip_op, holds, intervals_from_checks, relation};
use super::kernels::{KernelOutcome, KernelStep, outcome};
use super::m2_sign_chart;
use super::poly_extract::{self, coefficient, num_error, rat_expr};

fn residual(problem: &Expr) -> Option<Expr> {
    let (_, left, right) = relation(problem)?;
    Some(Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]))
}

fn linear_coefficients(problem: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(residual) = residual(problem) else {
        return Ok(None);
    };
    let Some(coefficients) = poly_extract::expression_coefficients(&residual, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    Ok(Some((
        coefficient(&coefficients, 1),
        coefficient(&coefficients, 0),
    )))
}

/// Emits the verified scaling step for a linear inequality.
pub(crate) fn linear_scaling(
    rule_id: &str,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some((a, b)) = linear_coefficients(problem, var)? else {
        return Ok(None);
    };
    let flipped = match rule_id {
        "ineq_linear_isolate" if a.is_positive() => false,
        "ineq_linear_flip_negative" if a.is_negative() => true,
        _ => return Ok(None),
    };
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let root = b.neg_val().checked_div(&a).map_err(num_error)?;
    let root_expr = rat_expr(&root);
    let after_op = if flipped { flip_op(op) } else { op };
    let after = Expr::rel(after_op, Expr::Symbol(var.clone()), root_expr.clone());
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::InequalityPreserved {
            scale: Some(rat_expr(&a)),
            flipped,
        },
        None,
        vec![root_expr, rat_expr(&a)],
    )))
}

fn rational_form(problem: &Expr, var: &SymbolId) -> Result<Option<RationalForm>, Unsupported> {
    let Some(residual) = residual(problem) else {
        return Ok(None);
    };
    extract_rational(&residual, var)
}

fn has_poles(form: &RationalForm) -> bool {
    form.denom.degree().is_some_and(|degree| degree >= 1) || !form.guards.is_empty()
}

fn solve_high_degree(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(out) = super::ineq_power::solve(current, problem, var)? {
        return Ok(Some(out));
    }
    super::ineq_factored::solve(current, problem, var)
}

/// Terminal polynomial sign-chart kernel.
pub(crate) fn polynomial_final(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some(form) = (match rational_form(problem, var) {
        Ok(form) => form,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
            return solve_high_degree(current, problem, var);
        }
        Err(err) => return Err(err),
    }) else {
        return solve_high_degree(current, problem, var);
    };
    if has_poles(&form) {
        return Ok(None);
    }
    polynomial_outcome(
        MethodId::InequalitySignChart,
        current,
        problem,
        var,
        &form.numer,
        Vec::new(),
        true,
    )
}

/// Terminal rational sign-chart kernel.
pub(crate) fn rational_final(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some(form) = (match rational_form(problem, var) {
        Ok(form) => form,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
            return solve_high_degree(current, problem, var);
        }
        Err(err) => return Err(err),
    }) else {
        return solve_high_degree(current, problem, var);
    };
    if !has_poles(&form) {
        return Ok(None);
    }
    let with_steps = matches!(relation(problem), Some((op, _, _)) if op != RelOp::Eq);
    rational_outcome(current, problem, var, &form, with_steps)
}

/// Final kernel dispatched by the plan's `BuildSignChart` phase.
pub(crate) fn build_sign_chart(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !matches!(
        method,
        MethodId::InequalityLinear | MethodId::InequalitySignChart
    ) {
        return Ok(None);
    }
    let Some(var) = target else { return Ok(None) };
    let Some(form) = (match rational_form(problem, var) {
        Ok(form) => form,
        Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
            return solve_high_degree(current, problem, var);
        }
        Err(err) => return Err(err),
    }) else {
        return solve_high_degree(current, problem, var);
    };
    if has_poles(&form) {
        rational_outcome(
            current,
            problem,
            var,
            &form,
            method == MethodId::InequalitySignChart,
        )
    } else {
        polynomial_outcome(
            method,
            current,
            problem,
            var,
            &form.numer,
            Vec::new(),
            method == MethodId::InequalitySignChart,
        )
    }
}

fn polynomial_outcome(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    poly: &UniPoly,
    guards: Vec<Constraint>,
    with_steps: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let chart_points = match m2_sign_chart::poly_points(poly, false) {
        Ok(points) => points,
        Err(err) => {
            if guards.is_empty()
                && let Some(power_outcome) = super::ineq_power::solve(current, problem, var)?
            {
                return Ok(Some(power_outcome));
            }
            return Err(err);
        }
    };
    let critical = m2_sign_chart::sorted_values(&chart_points)?;
    let intervals = intervals_from_checks(
        &critical,
        |sample| Ok(holds(op, poly.eval_surd(sample)?.sign_real()?)),
        |root| Ok(holds(op, poly.eval_surd(root)?.sign_real()?)),
    )?;
    let chart_guards = guards.clone();
    let result = with_critical_points(finish(current, var, intervals, guards)?, &critical)?;
    let (chart_expr, chart_op) = if method == MethodId::InequalityLinear
        && let Some((cur_op, _, _)) = relation(current)
    {
        (current, cur_op)
    } else {
        (problem, op)
    };
    let chart = m2_sign_chart::attach(
        result,
        chart_expr,
        var,
        chart_op,
        chart_points,
        &chart_guards,
    )?;
    if !with_steps {
        return Ok(chart);
    }
    let steps = sign_chart_steps(current, var, &critical);
    Ok(chart.map(|outcome| super::ineq_steps::prepend(outcome, steps)))
}

fn sign_chart_steps(
    current: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> Vec<(Option<&'static str>, KernelStep)> {
    let mut steps = Vec::new();
    if let Some(step) = super::ineq_steps::critical_points(current, var, critical) {
        steps.push(step);
    }
    if let Some(residual) = super::ineq_steps::residual_expr(current)
        && let Some(step) = super::ineq_steps::interval_tests(current, var, &residual, critical)
    {
        steps.push(step);
    }
    steps
}

fn rational_outcome(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    form: &RationalForm,
    with_steps: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let guards: Vec<_> = super::real_domain::intrinsic_domain(problem)
        .constraints
        .into_iter()
        .collect();
    let chart_points = rational_points(form, var)?;
    let critical = m2_sign_chart::sorted_values(&chart_points)?;
    let intervals = intervals_from_checks(
        &critical,
        |sample| Ok(holds(op, ratio_sign(form, sample)?)),
        |root| {
            if chart_points.iter().any(|p| p.pole && p.value == *root) {
                return Ok(false);
            }
            Ok(holds(op, ratio_sign(form, root)?))
        },
    )?;
    let chart_guards = guards.clone();
    let result = with_critical_points(finish(current, var, intervals, guards)?, &critical)?;
    let chart = m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)?;
    if !with_steps {
        return Ok(chart);
    }
    let steps = sign_chart_steps(current, var, &critical);
    Ok(chart.map(|outcome| super::ineq_steps::prepend(outcome, steps)))
}

fn with_critical_points(
    result: Option<KernelOutcome>,
    critical: &[QuadSurd],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(mut outcome) = result else {
        return Ok(None);
    };
    outcome
        .step
        .args
        .extend(critical.iter().map(QuadSurd::to_expr));
    Ok(Some(outcome))
}

fn ratio_sign(form: &RationalForm, point: &QuadSurd) -> Result<Ordering, Unsupported> {
    let numer = form.numer.eval_surd(point)?.sign_real()?;
    let denom = form.denom.eval_surd(point)?.sign_real()?;
    if denom == Ordering::Equal {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    Ok(match (numer, denom) {
        (Ordering::Equal, _) => Ordering::Equal,
        (left, right) if left == right => Ordering::Greater,
        _ => Ordering::Less,
    })
}

fn rational_points(
    form: &RationalForm,
    var: &SymbolId,
) -> Result<Vec<m2_sign_chart::ChartPoint>, Unsupported> {
    let mut chart_points = m2_sign_chart::poly_points(&form.numer, false)?;
    chart_points.extend(m2_sign_chart::poly_points(&form.denom, true)?);
    for guard in &form.guards {
        let Some(poly) = UniPoly::from_expr(guard, var)? else {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        };
        chart_points.extend(m2_sign_chart::poly_points(&poly, true)?);
    }
    Ok(chart_points)
}

/// For a closed irrational coefficient we can transport the sign, but
/// a rational sample value would be a value of a different expression.
pub(super) fn scaled_chart(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    form: &RationalForm,
    scale: Ordering,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, _, _)) = relation(problem) else {
        return Ok(None);
    };
    let merged = m2_sign_chart::merge_points(&rational_points(form, var)?)?;
    let critical: Vec<_> = merged.iter().map(|p| p.value.clone()).collect();
    let at = |x: &QuadSurd| {
        if merged.iter().any(|p| p.pole && p.value == *x) {
            return Some(None);
        }
        let sign = ratio_sign(form, x).ok()?;
        Some(Some(match scale {
            Ordering::Less => sign.reverse(),
            Ordering::Greater => sign,
            Ordering::Equal => Ordering::Equal,
        }))
    };
    let test = |x: &QuadSurd| {
        at(x)
            .map(|s| s.is_some_and(|s| holds(op, s)))
            .ok_or(Unsupported::OutOfScope("unknown_sign"))
    };
    let intervals = intervals_from_checks(&critical, test, test)?;
    let Some(mut detail) = super::ineq_chart::display(&critical, at, var, op) else {
        return Ok(None);
    };
    if let crate::ast::StepDetail::SignChart { points, .. } = &mut detail {
        for (point, source) in points.iter_mut().zip(merged) {
            point.multiplicity = source.multiplicity;
        }
    }
    let guards = super::real_domain::intrinsic_domain(problem)
        .constraints
        .into_iter()
        .collect();
    let mut result = with_critical_points(finish(current, var, intervals, guards)?, &critical)?;
    if let Some(out) = &mut result {
        out.step.detail = Some(detail);
    }
    Ok(result)
}
