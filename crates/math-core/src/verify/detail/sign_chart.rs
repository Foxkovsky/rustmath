//! Verification of `StepDetail::SignChart` critical points and intervals.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Confidence, CriticalPoint, Endpoint, Expr, SignInterval, SignValue, Step, SymbolId,
    VerifyFailure,
};

use super::super::domain_check;
use super::super::obligations::VerificationContext;
use super::{DetailOutcome, eval};

/// Verifies point ordering, interval partitioning and every interval sign.
pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    points: &[CriticalPoint],
    intervals: &[SignInterval],
) -> DetailOutcome {
    let mut failures = Vec::new();
    if !points_sorted(points) {
        failures.push(VerifyFailure::InvalidStepDetail(
            "sign_chart_points_unsorted",
        ));
    }
    if !partition_ok(points, intervals) {
        failures.push(VerifyFailure::InvalidStepDetail(
            "sign_chart_partition_mismatch",
        ));
    }
    // RealOrder has already checked every sign, cut and selection from
    // the replayed cover. Check the example points against those gaps.
    if matches!(step.obligation, crate::ast::Obligation::RealOrder(_)) {
        if intervals.iter().any(|iv| {
            iv.test_point
                .as_ref()
                .is_none_or(|t| !test_point_inside(iv, t))
        }) {
            failures.push(VerifyFailure::InvalidStepDetail(
                "sign_chart_test_point_outside",
            ));
        }
        return (
            failures.is_empty().then_some(Confidence::Proved),
            failures,
            BTreeMap::new(),
        );
    }
    if let Some(ok) = super::super::ineq_chart::detail(ctx.original_problem, var, points, intervals)
    {
        if !ok {
            failures.push(VerifyFailure::InvalidStepDetail("sign_chart_sign_mismatch"));
        }
        return (
            failures.is_empty().then_some(Confidence::Proved),
            failures,
            BTreeMap::new(),
        );
    }
    let orig_failures: Vec<_> = intervals
        .iter()
        .filter_map(|iv| check_interval(ctx, ctx.original_problem, var, iv))
        .collect();
    if !orig_failures.is_empty() {
        let before_ok = matches!(step.before, Expr::Rel(_, _, _))
            && intervals
                .iter()
                .all(|iv| check_interval(ctx, &step.before, var, iv).is_none());
        if !before_ok {
            failures.extend(orig_failures);
        }
    }
    let confidence = failures.is_empty().then_some(Confidence::Proved);
    (confidence, failures, BTreeMap::new())
}

fn points_sorted(points: &[CriticalPoint]) -> bool {
    points
        .windows(2)
        .all(|pair| real_cmp(&pair[0].value, &pair[1].value) == Some(Ordering::Less))
}

fn real_cmp(left: &Expr, right: &Expr) -> Option<Ordering> {
    let left = eval::constant_value(left)?;
    let right = eval::constant_value(right)?;
    left.cmp_real(&right).ok()
}

fn partition_ok(points: &[CriticalPoint], intervals: &[SignInterval]) -> bool {
    if intervals.len() != points.len() + 1 {
        return false;
    }
    if !matches!(
        intervals.first().map(|interval| &interval.lower),
        Some(Endpoint::NegInf)
    ) || !matches!(
        intervals.last().map(|interval| &interval.upper),
        Some(Endpoint::PosInf)
    ) {
        return false;
    }
    intervals.windows(2).enumerate().all(|(index, pair)| {
        endpoint_matches(&pair[0].upper, &points[index].value)
            && endpoint_matches(&pair[1].lower, &points[index].value)
    })
}

fn endpoint_matches(endpoint: &Endpoint, value: &Expr) -> bool {
    match endpoint {
        Endpoint::Finite(expr) => eval::equivalent(expr, value),
        Endpoint::NegInf | Endpoint::PosInf => false,
    }
}

fn check_interval(
    ctx: &VerificationContext<'_>,
    target_rel: &Expr,
    var: &SymbolId,
    interval: &SignInterval,
) -> Option<VerifyFailure> {
    let test_point = interval.test_point.as_ref()?;
    if !test_point_inside(interval, test_point) {
        return Some(VerifyFailure::InvalidStepDetail(
            "sign_chart_test_point_outside",
        ));
    }
    let body = super::residual_expr(target_rel);
    let substituted = domain_check::substitute_expr(&body, var, test_point);
    let value = eval::constant_value(&substituted);
    let violated = eval::constant_value(test_point).and_then(|point| {
        domain_check::violated_constraint(ctx.active_domain, target_rel, var, &point)
    });
    let sign = computed_sign(value.as_ref(), &substituted, violated.is_some());
    if sign != interval.sign {
        return Some(VerifyFailure::InvalidStepDetail("sign_chart_sign_mismatch"));
    }
    if let Some(expected) = interval.test_value.as_ref()
        && !value.is_some_and(|actual| eval::eval_diff_is_zero(&actual.to_expr(), expected))
    {
        return Some(VerifyFailure::InvalidStepDetail(
            "sign_chart_test_value_mismatch",
        ));
    }
    None
}

/// True when the sample lies strictly inside the open interval.
fn test_point_inside(interval: &SignInterval, test_point: &Expr) -> bool {
    let Some(point) = eval::constant_value(test_point) else {
        return false;
    };
    let above_lower = match &interval.lower {
        Endpoint::NegInf => true,
        Endpoint::PosInf => false,
        Endpoint::Finite(expr) => cmp_point(expr, &point) == Some(Ordering::Less),
    };
    let below_upper = match &interval.upper {
        Endpoint::NegInf => false,
        Endpoint::PosInf => true,
        Endpoint::Finite(expr) => cmp_point(expr, &point) == Some(Ordering::Greater),
    };
    above_lower && below_upper
}

fn cmp_point(endpoint: &Expr, point: &crate::canon::surd::QuadSurd) -> Option<Ordering> {
    eval::constant_value(endpoint)?.cmp_real(point).ok()
}

fn computed_sign(
    value: Option<&crate::canon::surd::QuadSurd>,
    substituted: &Expr,
    violated: bool,
) -> SignValue {
    if violated {
        return SignValue::Undefined;
    }
    if let Some(value) = value {
        return match value.sign_real().ok() {
            Some(Ordering::Greater) => SignValue::Pos,
            Some(Ordering::Less) => SignValue::Neg,
            Some(Ordering::Equal) => SignValue::Zero,
            _ => SignValue::Undefined,
        };
    }
    match super::super::numeric_eval::numeric_value(substituted) {
        Some(number) if number > 0.0 => SignValue::Pos,
        Some(number) if number < 0.0 => SignValue::Neg,
        _ => SignValue::Undefined,
    }
}
