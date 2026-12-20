//! Verified textbook intermediate steps for inequality derivations.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, StepKind, SymbolId, Unsupported};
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
    let Ok(Some(poly)) = UniPoly::from_expr(left, var) else {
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

/// Parses `sqrt(u)`, `root(n, u)`, or `u^(1/n)` (`2 <= n <= 8`) for radical inequalities.
pub(crate) fn parse_radical_term(expr: &Expr) -> Option<(u32, Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, args[0].clone())),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Expr::Int(deg) = &args[0] else {
                return None;
            };
            let n = deg.to_i64().filter(|n| (2..=8).contains(n))?;
            Some((n as u32, args[1].clone()))
        }
        Expr::Pow(base, exp) => {
            let Expr::Rat(q) = exp.as_ref() else {
                return None;
            };
            let n = q.denom().to_i64().filter(|n| (2..=8).contains(n))?;
            (q.numer().is_one()).then(|| (n as u32, base.as_ref().clone()))
        }
        _ => None,
    }
}

fn radical_holds(
    op: RelOp,
    degree: u32,
    radicand: &UniPoly,
    other: &UniPoly,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let value = radicand.eval_surd(point)?;
    let rhs = other.eval_surd(point)?;
    if degree.is_multiple_of(2) {
        if value.sign_real()? == Ordering::Less {
            return Ok(false);
        }
        if rhs.sign_real()? == Ordering::Less {
            return Ok(super::ineq_extra::holds(op, Ordering::Greater));
        }
    }
    Ok(super::ineq_extra::holds(
        op,
        value.checked_sub(&rhs.checked_pow(degree)?)?.sign_real()?,
    ))
}

type RadicalParts = (UniPoly, Vec<QuadSurd>, Vec<QuadSurd>, Vec<QuadSurd>);

fn radical_critical_parts(
    even: bool,
    degree: u32,
    radicand: &Expr,
    other: &Expr,
    inner: &UniPoly,
    rhs: &UniPoly,
    var: &SymbolId,
) -> Result<Option<RadicalParts>, Unsupported> {
    let domain_roots = if even {
        super::ineq_extra::roots_of(inner)?
    } else {
        Vec::new()
    };
    let raised = Expr::add(vec![
        radicand.clone(),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(other.clone(), Expr::int(i64::from(degree))),
        ]),
    ]);
    let Some(shifted) = UniPoly::from_expr(&raised, var)? else {
        return Ok(None);
    };
    let shifted_roots = super::ineq_extra::sorted_roots(super::ineq_extra::roots_of(&shifted)?)?;
    let mut critical = domain_roots.clone();
    if even {
        critical.extend(super::ineq_extra::roots_of(rhs)?);
    }
    critical.extend(shifted_roots.iter().cloned());
    let critical = super::ineq_extra::sorted_roots(critical)?;
    Ok(Some((shifted, domain_roots, shifted_roots, critical)))
}

/// Solves `root(n, radicand) op other` (`2 <= n <= 8`) with verified sign-chart steps.
#[allow(clippy::too_many_arguments)]
pub(crate) fn solve_nth_radical(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    original_op: RelOp,
    degree: u32,
    radicand: &Expr,
    other: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (Some(inner), Some(rhs)) = (
        UniPoly::from_expr(radicand, var)?,
        UniPoly::from_expr(other, var)?,
    ) else {
        return Ok(None);
    };
    let even = degree.is_multiple_of(2);
    let Some((shifted, domain_roots, shifted_roots, critical)) =
        radical_critical_parts(even, degree, radicand, other, &inner, &rhs, var)?
    else {
        return Ok(None);
    };
    let intervals = super::ineq_extra::intervals_from_checks(
        &critical,
        |p| radical_holds(op, degree, &inner, &rhs, p),
        |p| radical_holds(op, degree, &inner, &rhs, p),
    )?;
    let chart_roots = if even {
        radical_chart_roots(domain_roots, &shifted_roots, &inner, &rhs)?
    } else {
        shifted_roots.clone()
    };
    let chart_guards = if even {
        vec![Constraint::non_negative(radicand.clone())]
    } else {
        Vec::new()
    };
    let result = super::ineq_extra::finish(current, var, intervals, chart_guards.clone())?;
    let steps = radical_steps(
        current,
        var,
        degree,
        radicand,
        other,
        &shifted,
        &shifted_roots,
        &chart_roots,
    );
    let points = super::m2_sign_chart::points_of(chart_roots.iter().cloned());
    attach_chart(
        result,
        problem,
        var,
        original_op,
        points,
        &chart_guards,
        steps,
    )
}

/// Steps for a radical inequality: domain (for even roots), boundaries, sample checks.
#[allow(clippy::too_many_arguments)]
pub(crate) fn radical_steps(
    current: &Expr,
    var: &SymbolId,
    degree: u32,
    radicand: &Expr,
    other: &Expr,
    shifted: &UniPoly,
    candidates: &[QuadSurd],
    critical: &[QuadSurd],
) -> Vec<(Option<&'static str>, KernelStep)> {
    let even = degree.is_multiple_of(2);
    let residual = residual_expr(current);
    let mut steps = Vec::new();
    if even {
        let simplified = simplified_linear_guard(radicand, var, RelOp::Ge, RelOp::Le);
        steps.push(domain_guard(
            current,
            "ineq_radical_domain",
            Constraint::non_negative(radicand.clone()),
            simplified,
        ));
    }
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
        let mut boundary = Vec::new();
        if even {
            boundary.push(Expr::rel(RelOp::Ge, other.clone(), Expr::int(0)));
        }
        boundary.push(Expr::rel(
            RelOp::Eq,
            Expr::pow(other.clone(), Expr::int(i64::from(degree))),
            radicand.clone(),
        ));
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
