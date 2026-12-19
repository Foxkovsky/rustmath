//! Verified textbook intermediate steps for inequality derivations.

use crate::ast::{Constraint, Expr, RelOp, StepKind, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::factor::{factor_unipoly, factorization_to_expr};
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::relation;
use super::ineq_steps_build as build;
use super::kernels::{KernelOutcome, KernelStep, outcome};

pub(crate) use super::ineq_steps_build::{
    critical_points, domain_guard, exp_compare_step, exp_same_base, interval_tests, merge_guards,
    residual_expr, simplified_linear_guard,
};

/// Places the produced didactic steps before the terminal sign-chart step.
pub(crate) fn prepend(
    mut outcome: KernelOutcome,
    steps: Vec<(Option<&'static str>, KernelStep)>,
) -> KernelOutcome {
    let mut chain = steps;
    let Some(last_after) = chain.last().map(|(_, step)| step.after.clone()) else {
        return outcome;
    };
    let placeholder_after = outcome.step.after.clone();
    let mut terminal = std::mem::replace(
        &mut outcome.step,
        KernelStep {
            after: placeholder_after,
            obligation: build::preserved(),
            args: Vec::new(),
            kind: StepKind::Conclusion,
            rule: None,
            detail: None,
            substeps: Vec::new(),
        },
    );
    terminal.after = last_after;
    chain.push((None, terminal));
    chain.extend(std::mem::take(&mut outcome.extra_steps));
    let mut iter = chain.into_iter();
    if let Some((rule, mut first)) = iter.next() {
        if first.rule.is_none() {
            first.rule = rule;
        }
        outcome.step = first;
        outcome.extra_steps = iter.collect();
    }
    outcome
}

/// Factoring phase for `MethodId::InequalitySignChart`.
pub(crate) fn factor_poly_ineq(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((op, left, right)) = relation(current) else {
        return Ok(None);
    };
    if !build::is_zero(right) {
        return Ok(None);
    }
    let Some(poly) = UniPoly::from_expr(left, var)? else {
        return Ok(None);
    };
    if poly.degree().is_none_or(|degree| degree < 2) {
        return Ok(None);
    }
    let factorization = factor_unipoly(&poly)?;
    let repeated = factorization
        .factors
        .iter()
        .any(|factor| factor.multiplicity >= 2);
    if factorization.factors.len() < 2 && !repeated {
        return Ok(None);
    }
    let factored = factorization_to_expr(&factorization, var);
    let after = Expr::rel(op, factored, Expr::int(0));
    if after == *current || crate::verify::is_no_op(current, &after) {
        return Ok(None);
    }
    let mut result = outcome(after, build::preserved(), None, Vec::new());
    result.step.rule = Some("ineq_factor_poly");
    Ok(Some(result))
}

/// Verified critical-point and interval-test steps for a sign-chart inequality.
pub(crate) fn sign_chart_steps(
    current: &Expr,
    var: &SymbolId,
    problem: &Expr,
    critical: &[QuadSurd],
) -> Vec<(Option<&'static str>, KernelStep)> {
    let mut steps = Vec::new();
    if let Some(step) = critical_points(current, var, critical) {
        steps.push(step);
    }
    if let Some(residual) = residual_expr(problem)
        && let Some(step) = interval_tests(current, var, &residual, critical)
    {
        steps.push(step);
    }
    steps
}

/// Attaches the sign chart and places the didactic steps before it.
pub(crate) fn attach_chart(
    result: Option<KernelOutcome>,
    problem: &Expr,
    var: &SymbolId,
    op: RelOp,
    points: Vec<super::m2_sign_chart::ChartPoint>,
    guards: &[Constraint],
    steps: Vec<(Option<&'static str>, KernelStep)>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let chart = super::m2_sign_chart::attach(result, problem, var, op, points, guards)?;
    Ok(chart.map(|outcome| prepend(outcome, steps)))
}

/// Steps for a radical inequality: domain, boundaries, sample checks.
pub(crate) fn radical_steps(
    current: &Expr,
    var: &SymbolId,
    radicand: &Expr,
    other: &Expr,
    shifted: &UniPoly,
    candidates: &[QuadSurd],
    critical: &[QuadSurd],
) -> Vec<(Option<&'static str>, KernelStep)> {
    let residual = residual_expr(current);
    let simplified = simplified_linear_guard(radicand, var, RelOp::Ge, RelOp::Le);
    let mut steps = vec![domain_guard(
        current,
        "ineq_radical_domain",
        Constraint::non_negative(radicand.clone()),
        simplified,
    )];
    if let Some(mut step) = critical_points(current, var, candidates)
        && let Some(crate::ast::StepDetail::Calculations(lines)) = &mut step.1.detail
        && lines.len() == candidates.len()
    {
        for (row, candidate) in lines.iter_mut().zip(candidates) {
            if critical.contains(candidate) {
                row.lhs = Some(Expr::Symbol(var.clone()));
            } else {
                let at = super::parametric_helpers::substitute_into(
                    other,
                    &[(var.clone(), candidate.to_expr())].into(),
                );
                row.lhs = None;
                row.chain = vec![Expr::rel(RelOp::Lt, at, Expr::int(0))];
            }
        }
        let mut boundary = vec![
            Expr::rel(RelOp::Ge, other.clone(), Expr::int(0)),
            Expr::rel(
                RelOp::Eq,
                Expr::pow(other.clone(), Expr::int(2)),
                radicand.clone(),
            ),
        ];
        if shifted.degree() == Some(2)
            && let Ok(factors) = factor_unipoly(shifted)
            && factors.factors.len() == 2
        {
            boundary.push(Expr::rel(
                RelOp::Eq,
                factorization_to_expr(&factors, var),
                Expr::int(0),
            ));
        }
        lines.insert(
            0,
            super::param_steps::line(None, var, vec![Expr::System(boundary)]),
        );
        steps.push(step);
    }
    if let Some(residual) = residual
        && let Some(step) = interval_tests(current, var, &residual, critical)
    {
        steps.push(step);
    }
    steps
}

/// Steps for a logarithmic inequality: domain, boundaries, sample checks.
pub(crate) fn log_steps(
    current: &Expr,
    var: &SymbolId,
    argument: &Expr,
    critical: &[QuadSurd],
) -> Vec<(Option<&'static str>, KernelStep)> {
    let residual = residual_expr(current);
    let simplified = simplified_linear_guard(argument, var, RelOp::Gt, RelOp::Lt);
    let mut steps = vec![domain_guard(
        current,
        "ineq_log_domain",
        Constraint::positive(argument.clone()),
        simplified,
    )];
    if let Some(step) = critical_points(current, var, critical) {
        steps.push(step);
    }
    if let Some(residual) = residual
        && let Some(step) = interval_tests(current, var, &residual, critical)
    {
        steps.push(step);
    }
    steps
}

/// Steps for an exponential inequality: same-base rewrite and exponent check.
pub(crate) fn exponential_steps(
    current: &Expr,
    var: &SymbolId,
    base: &Expr,
    constant: &Expr,
    log: &QuadSurd,
    critical: &[QuadSurd],
) -> Vec<(Option<&'static str>, KernelStep)> {
    let residual = residual_expr(current);
    let Some(same_base) = exp_same_base(current, base, log, constant) else {
        return Vec::new();
    };
    let mut steps = vec![same_base];
    if let Some(residual) = residual
        && let Some(compare) = exp_compare_step(current, var, &residual, critical)
    {
        steps.push(compare);
    }
    steps
}

/// Chart endpoints for a radical inequality: domain roots plus valid zeros.
pub(crate) fn radical_chart_roots(
    mut domain_roots: Vec<QuadSurd>,
    shifted_roots: &[QuadSurd],
    inner: &UniPoly,
    rhs: &UniPoly,
) -> Result<Vec<QuadSurd>, Unsupported> {
    for root in shifted_roots {
        if inner.eval_surd(root)?.sign_real()? != core::cmp::Ordering::Less
            && rhs.eval_surd(root)?.sign_real()? != core::cmp::Ordering::Less
        {
            domain_roots.push(root.clone());
        }
    }
    super::ineq_extra::sorted_roots(domain_roots)
}

/// Sign intervals of an exponential inequality after the base-order check.
pub(crate) fn exponential_intervals(
    op: RelOp,
    radix: &QuadSurd,
    log: &QuadSurd,
    poly: &UniPoly,
    critical: &[QuadSurd],
) -> Result<Vec<crate::ast::Interval>, Unsupported> {
    let radix_order = radix
        .checked_sub(&QuadSurd::from_rat(&Rat::one()))?
        .sign_real()?;
    let effective = if radix_order == core::cmp::Ordering::Greater {
        op
    } else {
        super::ineq_extra::flip_op(op)
    };
    let check = |point: &QuadSurd| {
        Ok(super::ineq_extra::holds(
            effective,
            poly.eval_surd(point)?.checked_sub(log)?.sign_real()?,
        ))
    };
    super::ineq_extra::intervals_from_checks(critical, check, check)
}

/// Critical points of a logarithmic inequality: argument zeros and the bound.
pub(crate) fn log_critical(
    poly: &UniPoly,
    argument: &Expr,
    bound: &QuadSurd,
    var: &SymbolId,
) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    let shifted_expr = Expr::add(vec![
        argument.clone(),
        Expr::mul(vec![Expr::int(-1), bound.to_expr()]),
    ]);
    let Some(shifted) = UniPoly::from_expr(&shifted_expr, var)? else {
        return Ok(None);
    };
    let mut critical = super::ineq_extra::roots_of(poly)?;
    critical.extend(super::ineq_extra::roots_of(&shifted)?);
    Ok(Some(super::ineq_extra::sorted_roots(critical)?))
}
