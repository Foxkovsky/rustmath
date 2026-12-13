//! Exact closed sums for consecutive-factor infinite telescoping series.
//!
//! Covers `c / prod_{i=0..m-1}(n + s + i)` for small `m` and the two-factor
//! arithmetic-progression product; every other shape is rejected.
#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

/// Exact infinite sum and the comparison power `n^-power`.
pub(crate) struct ClosedTelescope {
    pub(crate) sum: Rat,
    pub(crate) power: i64,
}

/// Detects the two supported product shapes and returns their exact sum.
pub(crate) fn closed_telescope(body: &Expr, var: &SymbolId, lower: i64) -> Option<ClosedTelescope> {
    let form = extract_rational(body, var).ok()??;
    if form.numer.degree().is_some_and(|degree| degree > 0) {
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
    if let Some(shift) = consecutive_shift(&form.denom, degree) {
        let base = lower.checked_add(shift)?;
        if base < 1 {
            return None;
        }
        let mut product = Rat::one();
        for offset in 0..degree - 1 {
            let factor = Rat::from_i64(base.checked_add(i64::try_from(offset).ok()?)?);
            product = product.checked_mul(&factor).ok()?;
        }
        let divisor = Rat::from_i64(i64::try_from(degree).ok()? - 1)
            .checked_mul(&product)
            .ok()?;
        return Some(ClosedTelescope {
            sum: scale.checked_div(&divisor).ok()?,
            power: i64::try_from(degree).ok()?,
        });
    }
    progression_telescope(&form.denom, &scale, lower)
}

/// Integer shift `s` when `denom` is monic `prod_{i=0..degree-1}(n + s + i)`.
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

/// Two-factor `1 / ((a*n + b)(a*n + b + a))` with positive integer `a`.
fn progression_telescope(denom: &UniPoly, scale: &Rat, lower: i64) -> Option<ClosedTelescope> {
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
    Some(ClosedTelescope {
        sum: numerator.checked_div(&base).ok()?,
        power: 2,
    })
}
