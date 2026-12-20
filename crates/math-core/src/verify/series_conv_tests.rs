//! Alternating, comparison, and power-radius convergence certificates.
//!
//! Simple ratio-style verdicts stay in `series_convergence`; the exact
//! monotonicity and endpoint checks live here and fail closed.

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Confidence, Endpoint, Expr, SeriesConvergence, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;

use super::diff;
use super::domain_check::substitute_expr;
use super::m4_support::{self, int_value, is_zero, rational_limit, same, sign_of};
use super::numeric_eval;
use super::rational_eval;
use super::series_verify::{SumParts, constant_ratio, one_minus_square, ratio, sum_parts};

pub(super) type VerdictResult = Result<(bool, bool, Confidence), VerifyFailure>;

pub(super) fn pseries_power(body: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Expr::Pow(base, exponent) = body
        && let Some(outer) = m4_support::rat_value(exponent)
    {
        if matches!(base.as_ref(), Expr::Symbol(name) if name == var) && outer.is_negative() {
            return Some(numeric_eval::rat_expr(&outer.abs()));
        }
        if let Expr::Pow(inner_base, inner_exp) = base.as_ref()
            && matches!(inner_base.as_ref(), Expr::Symbol(name) if name == var)
            && let Some(inner) = m4_support::rat_value(inner_exp)
            && let Ok(prod) = inner.checked_mul(&outer)
            && prod.is_negative()
        {
            return Some(numeric_eval::rat_expr(&prod.abs()));
        }
    }
    if let Expr::Mul(items) = body {
        let mut power = None;
        for item in items {
            if !item.free_symbols().contains(var) || is_one_power(item) {
                continue;
            }
            let candidate = pseries_power(item, var)?;
            if power.is_some() {
                return None;
            }
            power = Some(candidate);
        }
        if power.is_some() {
            return power;
        }
        if !body.free_symbols().contains(var) {
            return Some(Expr::int(0));
        }
    }
    None
}

fn is_one_power(item: &Expr) -> bool {
    matches!(
        item,
        Expr::Pow(base, _) if base.free_symbols().is_empty() && same(base, &Expr::int(1))
    )
}

pub(super) fn leibniz_verdict(
    ctx: &super::obligations::VerificationContext<'_>,
    parts: &SumParts,
) -> VerdictResult {
    let base = alternating_base(&parts.body, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    let start = int_value(&parts.lower).unwrap_or(1);
    let confidence = match rational_limit(&base, &parts.var) {
        Some(value) if is_zero(&value) => Confidence::Proved,
        _ => match m4_support::limit_confidence(
            ctx.original_problem,
            base.clone(),
            &parts.var,
            Expr::infinity(),
            crate::ast::LimitDir::Both,
            &Expr::int(0),
        ) {
            Some(value) => value,
            None => return Err(VerifyFailure::SeriesMismatch),
        },
    };
    if confidence == Confidence::Numeric {
        return Ok((true, false, Confidence::Numeric));
    }
    if !leibniz_monotone(&base, &parts.var, start) {
        if rational_eval::fraction(&base).is_none()
            && numeric_positive_decreasing(&base, &parts.var, start)
        {
            return Ok((true, false, Confidence::Numeric));
        }
        return Err(VerifyFailure::SeriesMismatch);
    }
    let absolute = super::series_sums::absolute_base_converges(&base, &parts.var, start);
    Ok((true, absolute, confidence))
}

fn numeric_positive_decreasing(base: &Expr, var: &SymbolId, start: i64) -> bool {
    let base_k = start.max(1);
    let points = [0_i64, 1, 2, 5, 10, 50, 100, 1000];
    let mut prev: Option<f64> = None;
    for offset in points {
        let Ok(sample) = i32::try_from(base_k.saturating_add(offset)) else {
            return false;
        };
        let Some(value) = super::numeric_eval::eval_at(base, var, f64::from(sample)) else {
            return false;
        };
        if !value.is_finite() || value <= 0.0 || prev.is_some_and(|p| value >= p) {
            return false;
        }
        prev = Some(value);
    }
    true
}

pub(super) fn leibniz_monotone(base: &Expr, var: &SymbolId, start: i64) -> bool {
    monotone_difference(base, var, start) || monotone_derivative(base, var, start)
}

fn monotone_difference(base: &Expr, var: &SymbolId, start: i64) -> bool {
    let next = substitute_expr(
        base,
        var,
        &Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]),
    );
    let change = Expr::add(vec![next, Expr::mul(vec![Expr::int(-1), base.clone()])]);
    nonpositive_tail(&change, var, start)
}

fn monotone_derivative(base: &Expr, var: &SymbolId, start: i64) -> bool {
    let Ok(slope) = diff::differentiate(base, var) else {
        return false;
    };
    nonpositive_tail(&slope, var, start)
}

fn nonpositive_tail(expr: &Expr, var: &SymbolId, start: i64) -> bool {
    let tail = SymbolId::new("leibniz_tail");
    if expr.free_symbols().contains(&tail) {
        return false;
    }
    let shifted = substitute_expr(
        expr,
        var,
        &Expr::add(vec![Expr::Symbol(tail.clone()), Expr::int(start)]),
    );
    let Some((numer, denom)) = rational_eval::fraction(&shifted) else {
        return false;
    };
    let (Some(top), Some(bottom)) = (
        rational_eval::univariate(&numer, &tail),
        rational_eval::univariate(&denom, &tail),
    ) else {
        return false;
    };
    if !denominator_nonzero(&bottom) {
        return false;
    }
    matches!(
        (tail_sign(&top), tail_sign(&bottom)),
        (Some(Ordering::Less), Some(Ordering::Greater))
            | (Some(Ordering::Greater), Some(Ordering::Less))
            | (Some(Ordering::Equal), _)
    )
}

fn denominator_nonzero(denom: &BTreeMap<u32, QuadSurd>) -> bool {
    matches!(denom.get(&0), Some(constant) if !constant.is_zero())
        && tail_sign(denom).is_some_and(|sign| sign != Ordering::Equal)
}

fn tail_sign(poly: &BTreeMap<u32, QuadSurd>) -> Option<Ordering> {
    let mut positive = false;
    let mut negative = false;
    for coeff in poly.values() {
        match coeff.sign_real().ok()? {
            Ordering::Greater => positive = true,
            Ordering::Less => negative = true,
            Ordering::Equal => {}
        }
    }
    match (positive, negative) {
        (true, true) => None,
        (true, false) => Some(Ordering::Greater),
        (false, true) => Some(Ordering::Less),
        (false, false) => Some(Ordering::Equal),
    }
}

pub(super) fn alternating_base(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut kept = Vec::new();
    let mut alternating = false;
    for item in items {
        if is_alternating(item, var) {
            if alternating {
                return None;
            }
            alternating = true;
        } else {
            kept.push(item.clone());
        }
    }
    if !alternating {
        return None;
    }
    Some(match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    })
}

fn is_alternating(item: &Expr, var: &SymbolId) -> bool {
    match item {
        Expr::Pow(base, exponent) => {
            base.free_symbols().is_empty()
                && same(base, &Expr::int(-1))
                && crate::poly::unipoly::total_polynomial(exponent)
                && crate::poly::multivar::MultiPoly::from_expr(exponent)
                    .ok()
                    .flatten()
                    .is_some_and(|p| {
                        let c = p.coeffs_in(var);
                        p.degree_in(var) == 1
                            && c.get(&1)
                                .and_then(|a| a.as_constant())
                                .is_some_and(|v| v.abs().is_one())
                            && c.get(&0)
                                .is_none_or(|a| a.as_constant().is_some_and(|v| v.is_integer()))
                    })
        }
        _ => false,
    }
}

pub(super) fn comparison_verdict(parts: &SumParts, step: &Step) -> VerdictResult {
    let comparison = step.args.first().ok_or(VerifyFailure::SeriesMismatch)?;
    let quotient = Expr::mul(vec![
        parts.body.clone(),
        Expr::pow(comparison.clone(), Expr::int(-1)),
    ]);
    let limit = rational_limit(&quotient, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    if !matches!(sign_of(&limit), Some(Ordering::Greater)) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let p = pseries_power(comparison, &parts.var).ok_or(VerifyFailure::SeriesMismatch)?;
    let threshold = Expr::add(vec![p, Expr::mul(vec![Expr::int(-1), Expr::int(1)])]);
    match sign_of(&threshold) {
        Some(Ordering::Greater) => Ok((true, true, Confidence::Proved)),
        Some(_) => Ok((false, true, Confidence::Proved)),
        None => Err(VerifyFailure::SeriesMismatch),
    }
}

pub(super) fn radius_and_interval(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
    series: Option<&SeriesConvergence>,
) -> Result<Confidence, VerifyFailure> {
    let parts = sum_parts(ctx, step).ok_or(VerifyFailure::SeriesMismatch)?;
    if !parts.upper.is_pos_infinity() {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let series = series.ok_or(VerifyFailure::SeriesMismatch)?;
    if ctx.active_domain.base_set != crate::ast::BaseSet::Real
        || series.test != crate::ast::SeriesTestKind::RatioTest
        || series.verdict != crate::ast::ConvergenceVerdict::ConvergesAbsolutely
        || series.sum.is_some()
    {
        return Err(VerifyFailure::SeriesMismatch);
    }
    if step.detail.is_some() {
        return super::series_analytic::proved(
            ctx,
            super::series_scaled::check(&parts, step, series) == Some(true),
        );
    }
    if let Some(ok) = super::series_power_ext::verify_extended(&parts, series) {
        return if ok {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::SeriesMismatch)
        };
    }
    let radius = series.radius.clone().ok_or(VerifyFailure::SeriesMismatch)?;
    let (coefficient, x_var, center, scale) =
        extract_power_parts(&parts.body, &parts.var, &parts.lower)
            .ok_or(VerifyFailure::SeriesMismatch)?;
    if let Some(lower) = int_value(&parts.lower)
        && super::series_classical_sums::body_has_pole_from(&coefficient, &parts.var, lower)
    {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let base_radius = power_coeff_radius(&coefficient, &parts.var)?;
    let expected = if base_radius.is_pos_infinity() || is_zero(&base_radius) || scale.is_one() {
        base_radius
    } else {
        Expr::mul(vec![
            base_radius,
            Expr::pow(super::numeric_eval::rat_expr(&scale), Expr::int(-1)),
        ])
    };
    if !same(&expected, &radius) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let interval = series
        .interval
        .as_ref()
        .ok_or(VerifyFailure::SeriesMismatch)?;
    check_power_interval(interval, &center, &expected, &x_var, &parts)?;
    Ok(Confidence::Proved)
}

fn power_coeff_radius(coefficient: &Expr, var: &SymbolId) -> Result<Expr, VerifyFailure> {
    if is_zero(coefficient) {
        return Ok(Expr::infinity());
    }
    if let Some(r) = constant_ratio(coefficient, var, &Expr::int(0)) {
        return match sign_of(&r) {
            Some(Ordering::Equal) => Ok(Expr::infinity()),
            Some(Ordering::Greater) => Ok(Expr::pow(r, Expr::int(-1))),
            Some(Ordering::Less) => Ok(Expr::pow(Expr::mul(vec![Expr::int(-1), r]), Expr::int(-1))),
            None => Err(VerifyFailure::SeriesMismatch),
        };
    }
    let quotient = ratio(coefficient, var);
    match rational_limit(&quotient, var) {
        Some(limit) if is_zero(&limit) => Ok(Expr::infinity()),
        Some(limit) => Ok(Expr::pow(limit, Expr::int(-1))),
        None => match degree_class(&quotient, var) {
            Some(Ordering::Greater) => Ok(Expr::int(0)),
            Some(Ordering::Less) => Ok(Expr::infinity()),
            _ => Err(VerifyFailure::SeriesMismatch),
        },
    }
}

fn check_power_interval(
    interval: &crate::ast::Interval,
    center: &Expr,
    radius: &Expr,
    x_var: &SymbolId,
    parts: &SumParts,
) -> Result<(), VerifyFailure> {
    if radius.is_pos_infinity() {
        let full = matches!(interval.lower().endpoint(), Endpoint::NegInf)
            && !interval.lower().is_inclusive()
            && matches!(interval.upper().endpoint(), Endpoint::PosInf)
            && !interval.upper().is_inclusive();
        return full.then_some(()).ok_or(VerifyFailure::SeriesMismatch);
    }
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (interval.lower().endpoint(), interval.upper().endpoint())
    else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    if is_zero(radius) {
        let ok = interval.lower().is_inclusive()
            && interval.upper().is_inclusive()
            && same(lo, center)
            && same(hi, center);
        return ok.then_some(()).ok_or(VerifyFailure::SeriesMismatch);
    }
    let expected_lo = Expr::add(vec![
        center.clone(),
        Expr::mul(vec![Expr::int(-1), radius.clone()]),
    ]);
    let expected_hi = Expr::add(vec![center.clone(), radius.clone()]);
    if !same(lo, &expected_lo) || !same(hi, &expected_hi) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    for bound in [interval.lower(), interval.upper()] {
        let Endpoint::Finite(point) = bound.endpoint() else {
            return Err(VerifyFailure::SeriesMismatch);
        };
        let term = substitute_expr(&parts.body, x_var, point);
        let converges = endpoint_convergence(&term, parts).ok_or(VerifyFailure::SeriesMismatch)?;
        if converges != bound.is_inclusive() {
            return Err(VerifyFailure::SeriesMismatch);
        }
    }
    Ok(())
}

pub(super) fn degree_class(expr: &Expr, var: &SymbolId) -> Option<Ordering> {
    let (num, den) = rational_eval::fraction(expr)?;
    let top = rational_eval::univariate(&num, var)?;
    let bottom = rational_eval::univariate(&den, var)?;
    Some(top.keys().next_back()?.cmp(bottom.keys().next_back()?))
}

fn extract_power_parts(
    body: &Expr,
    index: &SymbolId,
    lower: &Expr,
) -> Option<(Expr, SymbolId, Expr, crate::num::Rat)> {
    let lower_val = int_value(lower)?;
    let x_var = series_variable(body, index)?;
    let factors: Vec<&Expr> = match body {
        Expr::Mul(items) => items.iter().collect(),
        other => vec![other],
    };
    let mut kept = Vec::new();
    let mut linear_pow: Option<(Expr, crate::num::Rat)> = None;
    for factor in factors {
        if !factor.free_symbols().contains(&x_var) {
            kept.push(factor.clone());
            continue;
        }
        if linear_pow.is_some() {
            return None;
        }
        let Expr::Pow(base, exp) = factor else {
            return None;
        };
        let shift = shifted_index_offset(exp, index)?;
        if lower_val.checked_add(shift)? < 0 || base.free_symbols().contains(index) {
            return None;
        }
        let poly = crate::poly::unipoly::UniPoly::from_expr(base, &x_var).ok()??;
        if poly.degree() != Some(1) {
            return None;
        }
        let slope = poly.coeff(1);
        let center_rat = poly.coeff(0).neg_val().checked_div(&slope).ok()?;
        linear_pow = Some((super::numeric_eval::rat_expr(&center_rat), slope.abs()));
    }
    let (center, scale) = linear_pow?;
    let coeff = match kept.len() {
        0 => Expr::int(1),
        1 => kept.into_iter().next()?,
        _ => Expr::mul(kept),
    };
    Some((coeff, x_var, center, scale))
}

fn shifted_index_offset(exp: &Expr, index: &SymbolId) -> Option<i64> {
    if matches!(exp, Expr::Symbol(sym) if sym == index) {
        return Some(0);
    }
    let poly = crate::poly::unipoly::UniPoly::from_expr(exp, index).ok()??;
    if poly.degree() == Some(1) && poly.coeff(1).is_one() && poly.coeff(0).is_integer() {
        poly.coeff(0).numer().to_i64()
    } else {
        None
    }
}

fn series_variable(body: &Expr, index: &SymbolId) -> Option<SymbolId> {
    let symbols = body.free_symbols();
    let mut candidates = symbols.into_iter().filter(|name| name != index);
    let first = candidates.next()?;
    if candidates.next().is_some() {
        None
    } else {
        Some(first)
    }
}

fn endpoint_convergence(term: &Expr, parts: &SumParts) -> Option<bool> {
    if let Some(r) = constant_ratio(term, &parts.var, &Expr::int(0)) {
        return sign_of(&one_minus_square(&r)).map(|sign| sign == Ordering::Greater);
    }
    if let Some(p) = pseries_power(term, &parts.var) {
        return sign_of(&Expr::add(vec![
            p,
            Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
        ]))
        .map(|sign| sign == Ordering::Greater);
    }
    if let Some(base) = alternating_base(term, &parts.var) {
        let limit = rational_limit(&base, &parts.var)?;
        if !is_zero(&limit) {
            return Some(false);
        }
        let start = int_value(&parts.lower).unwrap_or(1);
        return Some(leibniz_monotone(&base, &parts.var, start));
    }
    None
}
