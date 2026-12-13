//! Independent exact sums for consecutive-factor telescoping series.
//!
//! Recomputes the same two product shapes as the engine without sharing its
//! detector; anything else yields no expected sum and fails closed.

use crate::ast::Expr;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::m4_support::int_value;
use super::numeric_eval::rat_expr;
use super::series_verify::SumParts;

/// Recomputes the exact infinite sum, or `None` when the shape is unsupported.
pub(super) fn expected_sum(parts: &SumParts) -> Option<Expr> {
    let lower = int_value(&parts.lower)?;
    let form = extract_rational(&parts.body, &parts.var).ok()??;
    if super::series_classical_sums::has_rational_pole_from(&form, &parts.var, lower)
        || form.numer.degree().is_some_and(|degree| degree > 0)
    {
        return None;
    }
    let scale = form.numer.coeff(0);
    if !scale.is_positive() {
        return None;
    }
    let degree = form.denom.degree()?;
    if !(2..=4).contains(&degree) {
        return None;
    }
    let sum = consecutive_sum(&form.denom, degree, &scale, lower)
        .or_else(|| progression_sum(&form.denom, &scale, lower))?;
    Some(rat_expr(&sum))
}

/// Sum of `scale / prod_{i=0..degree-1}(n + s + i)` for integer `s`.
fn consecutive_sum(denom: &UniPoly, degree: usize, scale: &Rat, lower: i64) -> Option<Rat> {
    let shift = consecutive_shift(denom, degree)?;
    let start = lower.checked_add(shift)?;
    if start < 1 {
        return None;
    }
    let mut product = Rat::one();
    for offset in 0..degree - 1 {
        let factor = Rat::from_i64(start.checked_add(i64::try_from(offset).ok()?)?);
        product = product.checked_mul(&factor).ok()?;
    }
    let divisor = Rat::from_i64(i64::try_from(degree).ok()? - 1)
        .checked_mul(&product)
        .ok()?;
    scale.checked_div(&divisor).ok()
}

fn consecutive_shift(denom: &UniPoly, degree: usize) -> Option<i64> {
    let count = Rat::from_i64(i64::try_from(degree).ok()?);
    let triangle = Rat::from_i64(i64::try_from(degree * (degree - 1) / 2).ok()?);
    let shift = denom
        .coeff(degree - 1)
        .checked_sub(&triangle)
        .ok()?
        .checked_div(&count)
        .ok()?;
    if !shift.is_integer() {
        return None;
    }
    let shift = shift.numer().to_i64()?;
    let mut expected = vec![Rat::one()];
    for offset in 0..degree {
        let root = Rat::from_i64(shift.checked_add(i64::try_from(offset).ok()?)?);
        expected = mul_linear(&expected, &root)?;
    }
    (expected.as_slice() == denom.coeffs()).then_some(shift)
}

fn mul_linear(coeffs: &[Rat], root: &Rat) -> Option<Vec<Rat>> {
    let mut next = vec![Rat::zero(); coeffs.len() + 1];
    for (index, coeff) in coeffs.iter().enumerate() {
        next[index] = next[index]
            .checked_add(&coeff.checked_mul(root).ok()?)
            .ok()?;
        next[index + 1] = next[index + 1].checked_add(coeff).ok()?;
    }
    Some(next)
}

/// Sum of `scale / ((a*n + b)(a*n + b + a))` with positive integer `a`.
fn progression_sum(denom: &UniPoly, scale: &Rat, lower: i64) -> Option<Rat> {
    if denom.degree() != Some(2) {
        return None;
    }
    let shift = denom
        .coeff(1)
        .checked_sub(&Rat::one())
        .ok()?
        .checked_div(&Rat::from_i64(2))
        .ok()?;
    let next = shift.checked_add(&Rat::one()).ok()?;
    if shift.checked_mul(&next).ok()? != denom.coeff(0) {
        return None;
    }
    let step = shift.denom().to_i64()?;
    let offset = shift.numer().to_i64()?;
    if step <= 0 {
        return None;
    }
    let base = Rat::from_i64(step)
        .checked_mul(&Rat::from_i64(lower))
        .ok()?
        .checked_add(&Rat::from_i64(offset))
        .ok()?;
    if !base.is_positive() {
        return None;
    }
    let numerator = scale.checked_mul(&Rat::from_i64(step)).ok()?;
    numerator.checked_div(&base).ok()
}
