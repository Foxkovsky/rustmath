//! Verified sign-chart detail construction for inequality answers.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Constraint, CriticalPoint, Endpoint, Expr, Interval, RelOp, SignInterval, SignValue,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::sample_between;
use super::ineq_roots::{
    exact_value, guard_violated, one, point_in_intervals, residual_expr, test_value_supported,
};
use super::kernels::KernelOutcome;
use super::parametric_helpers::substitute_into;

#[derive(Clone)]
pub(super) struct ChartPoint {
    pub(super) value: QuadSurd,
    pub(super) pole: bool,
    pub(super) multiplicity: u8,
}

pub(super) fn poly_points(poly: &UniPoly, pole: bool) -> Result<Vec<ChartPoint>, Unsupported> {
    let extraction = super::alg_eq::real_roots(poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    let mut points = Vec::with_capacity(extraction.roots.len());
    for (expr, multiplicity) in extraction.roots {
        let Some(value) = QuadSurd::try_from_expr(&expr)? else {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        };
        points.push(ChartPoint {
            value,
            pole,
            multiplicity,
        });
    }
    Ok(points)
}

pub(super) fn points_of(values: impl IntoIterator<Item = QuadSurd>) -> Vec<ChartPoint> {
    values
        .into_iter()
        .map(|value| ChartPoint {
            value,
            pole: false,
            multiplicity: 1,
        })
        .collect()
}

pub(super) fn sorted_values(points: &[ChartPoint]) -> Result<Vec<QuadSurd>, Unsupported> {
    Ok(merge_points(points)?
        .into_iter()
        .map(|point| point.value)
        .collect())
}

pub(super) fn merge_points(points: &[ChartPoint]) -> Result<Vec<ChartPoint>, Unsupported> {
    let mut sorted = points.to_vec();
    let mut failed = false;
    sorted.sort_by(|left, right| match left.value.cmp_real(&right.value) {
        Ok(ordering) => ordering,
        Err(_) => {
            failed = true;
            Ordering::Equal
        }
    });
    if failed {
        return Err(Unsupported::OutOfScope("unorderable_chart_point"));
    }
    let mut merged: Vec<ChartPoint> = Vec::new();
    for point in sorted {
        match merged.last_mut() {
            Some(previous) if previous.value.cmp_real(&point.value)? == Ordering::Equal => {
                previous.pole |= point.pole;
                previous.multiplicity = previous.multiplicity.max(point.multiplicity);
            }
            Some(_) => merged.push(point),
            None => merged.push(point),
        }
    }
    Ok(merged)
}

/// Attaches a verified `SignChart` to a terminal inequality outcome.
pub(super) fn attach(
    result: Option<KernelOutcome>,
    problem: &Expr,
    var: &SymbolId,
    op: RelOp,
    points: Vec<ChartPoint>,
    guards: &[Constraint],
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(mut outcome) = result else {
        return Ok(None);
    };
    let intervals = match outcome.answer.as_ref() {
        Some(Answer::IntervalSet { intervals, .. }) => intervals.clone(),
        _ => Vec::new(),
    };
    outcome.step.detail = Some(detail(problem, var, op, &points, &intervals, guards)?);
    Ok(Some(outcome))
}

/// Builds points and intervals without repeating the problem-specific chart data.
fn detail(
    problem: &Expr,
    var: &SymbolId,
    op: RelOp,
    points: &[ChartPoint],
    answer: &[Interval],
    guards: &[Constraint],
) -> Result<StepDetail, Unsupported> {
    let merged = merge_points(points)?;
    let residual = residual_expr(problem);
    let chart_points = merged
        .iter()
        .map(|point| CriticalPoint {
            value: point.value.to_expr(),
            is_pole: point.pole,
            included: point_in_intervals(&point.value, answer, true),
            multiplicity: point.multiplicity.max(1),
        })
        .collect();
    Ok(StepDetail::SignChart {
        var: var.clone(),
        points: chart_points,
        intervals: chart_intervals(&merged, op, &residual, var, answer, guards)?,
    })
}

/// Choose one exact example in each open gap for the presentation.
pub(super) fn chart_ranges<'a>(
    values: impl Iterator<Item = &'a QuadSurd>,
) -> Result<Vec<(Endpoint, Endpoint, QuadSurd)>, Unsupported> {
    let mut lower: Option<&QuadSurd> = None;
    let mut gaps = Vec::new();
    for upper in values.map(Some).chain(std::iter::once(None)) {
        let sample = match (lower, upper) {
            (Some(l), Some(r)) => sample_between(l, r)?,
            (None, Some(r)) => r.checked_sub(&one())?,
            (Some(l), None) => l.checked_add(&one())?,
            (None, None) => QuadSurd::from_rat(&Rat::zero()),
        };
        gaps.push((
            lower.map_or(Endpoint::NegInf, |x| Endpoint::Finite(x.to_expr())),
            upper.map_or(Endpoint::PosInf, |x| Endpoint::Finite(x.to_expr())),
            sample,
        ));
        lower = upper;
    }
    Ok(gaps)
}

fn chart_intervals(
    points: &[ChartPoint],
    op: RelOp,
    residual: &Expr,
    var: &SymbolId,
    answer: &[Interval],
    guards: &[Constraint],
) -> Result<Vec<SignInterval>, Unsupported> {
    chart_ranges(points.iter().map(|p| &p.value))?
        .iter()
        .map(|(lower, upper, sample)| {
            Ok(interval_entry(
                lower.clone(),
                upper.clone(),
                sample,
                op,
                residual,
                var,
                answer,
                guards,
            ))
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn interval_entry(
    lower: Endpoint,
    upper: Endpoint,
    sample: &QuadSurd,
    op: RelOp,
    residual: &Expr,
    var: &SymbolId,
    answer: &[Interval],
    guards: &[Constraint],
) -> SignInterval {
    let selected = point_in_intervals(sample, answer, false);
    let violated = guard_violated(guards, var, sample);
    let mut bindings = std::collections::BTreeMap::new();
    bindings.insert(var.clone(), sample.to_expr());
    let substituted = substitute_into(residual, &bindings);
    let value = (!violated).then(|| exact_value(&substituted)).flatten();
    SignInterval {
        lower,
        upper,
        test_point: Some(sample.to_expr()),
        sign: if violated {
            SignValue::Undefined
        } else {
            sign_of(value.as_ref(), op, selected)
        },
        test_value: value
            .filter(|_| test_value_supported(residual))
            .map(|value| value.to_expr()),
        selected,
    }
}

fn sign_of(value: Option<&QuadSurd>, op: RelOp, selected: bool) -> SignValue {
    if let Some(ordering) = value.and_then(|value| value.sign_real().ok()) {
        return match ordering {
            Ordering::Greater => SignValue::Pos,
            Ordering::Less => SignValue::Neg,
            Ordering::Equal => SignValue::Zero,
        };
    }
    let (satisfies, opposite) = match op {
        RelOp::Lt | RelOp::Le => (SignValue::Neg, SignValue::Pos),
        RelOp::Gt | RelOp::Ge => (SignValue::Pos, SignValue::Neg),
        RelOp::Neq | RelOp::Eq => return SignValue::Undefined,
    };
    if selected { satisfies } else { opposite }
}
