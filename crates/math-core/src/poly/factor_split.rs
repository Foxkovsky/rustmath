//! Pattern and bounded splittings for exact univariate factorization.

use super::factor::{Factor, factor_unipoly};
use super::unipoly::UniPoly;
use crate::ast::Unsupported;
use crate::num::Rat;

/// Absolute bound for the constant and linear coefficients of a quadratic
/// candidate in [`split_monic_quadratic`].
const MAX_QUADRATIC_FACTOR_ABS: i64 = 64;

pub(super) fn split_special(p: UniPoly) -> Result<Vec<Factor>, Unsupported> {
    if p.degree().is_none_or(|degree| degree == 0) {
        return Ok(Vec::new());
    }
    if p.degree() == Some(4)
        && p.coeff(3).is_zero()
        && p.coeff(1).is_zero()
        && let Some(parts) = split_biquadratic(&p)?
    {
        return split_parts(parts);
    }
    if p.degree() == Some(6)
        && is_sextic_pattern(&p)
        && let Some(parts) = split_sextic(&p)?
    {
        return split_parts(parts);
    }
    if let Some(parts) = split_even(&p)? {
        return split_parts(parts);
    }
    if let Some(parts) = split_reciprocal_even(&p)? {
        return split_parts(parts);
    }
    if p.degree().is_some_and(|degree| degree == 4 || degree == 5)
        && let Some(parts) = split_monic_quadratic(&p)?
    {
        return split_parts(parts);
    }
    Ok(vec![Factor {
        poly: p,
        multiplicity: 1,
    }])
}

fn split_parts(parts: Vec<UniPoly>) -> Result<Vec<Factor>, Unsupported> {
    let mut factors = Vec::new();
    for part in parts {
        factors.extend(split_special(part)?);
    }
    Ok(factors)
}

/// Factors `g(x^2)` by factoring `g(u)` and substituting `u = x^2` back.
fn split_even(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let Some(degree) = p.degree() else {
        return Ok(None);
    };
    if degree < 4 || !degree.is_multiple_of(2) {
        return Ok(None);
    }
    if (0..=degree).any(|index| !index.is_multiple_of(2) && !p.coeff(index).is_zero()) {
        return Ok(None);
    }
    let in_u = UniPoly::from_coeffs(
        (0..=degree / 2)
            .map(|index| p.coeff(index.saturating_mul(2)))
            .collect(),
    )?;
    let factorization = factor_unipoly(&in_u)?;
    if factorization.content != Rat::one() {
        return Err(Unsupported::OutOfScope("factor_internal_error"));
    }
    let nontrivial = factorization.factors.len() >= 2
        || factorization
            .factors
            .iter()
            .any(|factor| factor.multiplicity >= 2);
    if !nontrivial {
        return Ok(None);
    }
    let mut parts = Vec::new();
    for factor in factorization.factors {
        let substituted = substitute_square(&factor.poly)?;
        for _ in 0..factor.multiplicity {
            parts.push(substituted.clone());
        }
    }
    if parts.len() == 1 && parts[0] == *p {
        return Ok(None);
    }
    verify_product(p, &parts)?;
    Ok(Some(parts))
}

fn substitute_square(p: &UniPoly) -> Result<UniPoly, Unsupported> {
    let degree = p.degree().map_or(0, |value| value.saturating_mul(2));
    let mut coeffs = vec![Rat::zero(); degree.saturating_add(1)];
    for (index, coeff) in p.coeffs().iter().enumerate() {
        coeffs[index.saturating_mul(2)] = coeff.clone();
    }
    UniPoly::from_coeffs(coeffs)
}

/// Searches monic quadratic factors `x^2 + p*x + q` with small integer `p, q`.
fn split_monic_quadratic(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let integral_c0 = p
        .coeffs()
        .iter()
        .all(Rat::is_integer)
        .then(|| p.coeff(0).numer().to_i64())
        .flatten();
    for constant in -MAX_QUADRATIC_FACTOR_ABS..=MAX_QUADRATIC_FACTOR_ABS {
        if constant == 0 {
            continue;
        }
        if let Some(c0) = integral_c0
            && c0 != 0
            && c0.checked_rem(constant) != Some(0)
        {
            continue;
        }
        for linear in -MAX_QUADRATIC_FACTOR_ABS..=MAX_QUADRATIC_FACTOR_ABS {
            let factor = UniPoly::from_coeffs(vec![
                Rat::from_i64(constant),
                Rat::from_i64(linear),
                Rat::one(),
            ])?;
            let (quotient, remainder) = p.checked_div_rem(&factor)?;
            if !remainder.is_zero() || quotient.degree().is_none_or(|degree| degree == 0) {
                continue;
            }
            if factor.checked_mul(&quotient)? != *p {
                return Err(Unsupported::OutOfScope("factor_internal_error"));
            }
            return Ok(Some(vec![factor, quotient]));
        }
    }
    Ok(None)
}

fn verify_product(original: &UniPoly, parts: &[UniPoly]) -> Result<(), Unsupported> {
    let mut product = UniPoly::one();
    for part in parts {
        product = product.checked_mul(part)?;
    }
    if product == *original {
        Ok(())
    } else {
        Err(Unsupported::OutOfScope("factor_internal_error"))
    }
}

fn split_biquadratic(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let in_u = UniPoly::from_coeffs(vec![p.coeff(0), p.coeff(2), Rat::one()])?;
    let roots = super::factor::rational_roots(&in_u)?;
    if !roots.is_empty() {
        return Ok(Some(divide_roots(p, &roots, quadratic_factor)?));
    }
    let Some(s) = exact_sqrt(&p.coeff(0))? else {
        return Ok(None);
    };
    let t_squared = Rat::from_i64(2)
        .checked_mul(&s)
        .map_err(crate::canon::eval::to_unsupported)?
        .checked_sub(&p.coeff(2))
        .map_err(crate::canon::eval::to_unsupported)?;
    let Some(t) = exact_sqrt(&t_squared)? else {
        return Ok(None);
    };
    let left = UniPoly::from_coeffs(vec![s.clone(), t.neg_val(), Rat::one()])?;
    let right = UniPoly::from_coeffs(vec![s, t, Rat::one()])?;
    Ok(Some(vec![left, right]))
}

fn split_sextic(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let constant = p.coeff(0);
    let cube = p.coeff(3);
    let in_u = UniPoly::from_coeffs(vec![constant.clone(), cube.clone(), Rat::one()])?;
    let roots = super::factor::rational_roots(&in_u)?;
    if !roots.is_empty() {
        return Ok(Some(divide_roots(p, &roots, cubic_factor)?));
    }
    if !cube.is_zero() {
        return Ok(None);
    }
    let in_square = UniPoly::from_coeffs(vec![constant, Rat::zero(), Rat::zero(), Rat::one()])?;
    let roots = super::factor::rational_roots(&in_square)?;
    if roots.is_empty() {
        return Ok(None);
    }
    Ok(Some(divide_roots(p, &roots, quadratic_factor)?))
}

fn divide_roots(
    p: &UniPoly,
    roots: &[(Rat, u32)],
    make: impl Fn(&Rat) -> Result<UniPoly, Unsupported>,
) -> Result<Vec<UniPoly>, Unsupported> {
    let mut remaining = p.clone();
    let mut parts = Vec::new();
    for (root, multiplicity) in roots {
        let factor = make(root)?;
        for _ in 0..*multiplicity {
            let (quotient, remainder) = remaining.checked_div_rem(&factor)?;
            if !remainder.is_zero() {
                return Err(Unsupported::OutOfScope("factor_internal_error"));
            }
            parts.push(factor.clone());
            remaining = quotient;
        }
    }
    if remaining.degree().is_some_and(|degree| degree > 0) {
        parts.push(remaining);
    }
    Ok(parts)
}

fn is_sextic_pattern(p: &UniPoly) -> bool {
    p.coeff(5).is_zero() && p.coeff(4).is_zero() && p.coeff(2).is_zero() && p.coeff(1).is_zero()
}

fn quadratic_factor(root: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![root.neg_val(), Rat::zero(), Rat::one()])
}

fn cubic_factor(root: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![root.neg_val(), Rat::zero(), Rat::zero(), Rat::one()])
}

/// Factors monic palindromic or skew-palindromic polynomials of degree 4 or 6
/// via the exact rational substitution `t = x + 1/x` (or `t = x - 1/x`).
fn split_reciprocal_even(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let Some((reduced, skew)) = reciprocal_reduced_poly(p)? else {
        return Ok(None);
    };
    let roots = super::factor::rational_roots(&reduced)?;
    if roots.is_empty() {
        return Ok(None);
    }
    let parts = divide_roots(p, &roots, |r| {
        let c0 = if skew { Rat::from_i64(-1) } else { Rat::one() };
        UniPoly::from_coeffs(vec![c0, r.neg_val(), Rat::one()])
    })?;
    if parts.len() == 1 && parts[0] == *p {
        return Ok(None);
    }
    verify_product(p, &parts)?;
    Ok(Some(parts))
}

fn reciprocal_reduced_poly(p: &UniPoly) -> Result<Option<(UniPoly, bool)>, Unsupported> {
    let one = Rat::one();
    let neg_one = Rat::from_i64(-1);
    let to_u = crate::canon::eval::to_unsupported;
    match p.degree() {
        Some(4) if p.coeff(4) == one && p.coeff(0) == one && p.coeff(1) == p.coeff(3) => {
            let c0 = p.coeff(2).checked_sub(&Rat::from_i64(2)).map_err(to_u)?;
            Ok(Some((
                UniPoly::from_coeffs(vec![c0, p.coeff(3), one])?,
                false,
            )))
        }
        Some(4) if p.coeff(4) == one && p.coeff(0) == one && p.coeff(1) == p.coeff(3).neg_val() => {
            let c0 = p.coeff(2).checked_add(&Rat::from_i64(2)).map_err(to_u)?;
            Ok(Some((
                UniPoly::from_coeffs(vec![c0, p.coeff(3), one])?,
                true,
            )))
        }
        Some(6)
            if p.coeff(6) == one
                && p.coeff(0) == one
                && p.coeff(1) == p.coeff(5)
                && p.coeff(2) == p.coeff(4) =>
        {
            let (b, c, d) = (p.coeff(5), p.coeff(4), p.coeff(3));
            let c1 = c.checked_sub(&Rat::from_i64(3)).map_err(to_u)?;
            let c0 = d
                .checked_sub(&b.checked_mul(&Rat::from_i64(2)).map_err(to_u)?)
                .map_err(to_u)?;
            Ok(Some((UniPoly::from_coeffs(vec![c0, c1, b, one])?, false)))
        }
        Some(6)
            if p.coeff(6) == one
                && p.coeff(0) == neg_one
                && p.coeff(1) == p.coeff(5)
                && p.coeff(2) == p.coeff(4).neg_val() =>
        {
            let (b, c, d) = (p.coeff(5), p.coeff(4), p.coeff(3));
            let c1 = c.checked_add(&Rat::from_i64(3)).map_err(to_u)?;
            let c0 = d
                .checked_add(&b.checked_mul(&Rat::from_i64(2)).map_err(to_u)?)
                .map_err(to_u)?;
            Ok(Some((UniPoly::from_coeffs(vec![c0, c1, b, one])?, true)))
        }
        _ => Ok(None),
    }
}

fn exact_sqrt(value: &Rat) -> Result<Option<Rat>, Unsupported> {
    if value.is_negative() {
        return Ok(None);
    }
    value
        .checked_exact_sqrt()
        .map_err(crate::canon::eval::to_unsupported)
}
