//! Polynomial primitives for algebraic boundaries with a real parameter.
use super::{MultiPoly, UniPoly};
use crate::ast::SymbolId;
use crate::num::Rat;

/// Checks if a univariate polynomial `p(a)` equals `q(a)^2` (with rational sqrt lead).
pub(crate) fn perfect_square_unipoly(poly: &UniPoly) -> Option<UniPoly> {
    if poly.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = poly.degree()?;
    if deg % 2 != 0 {
        return None;
    }
    let lead = poly.coeff(deg);
    if lead.is_negative() {
        return None;
    }
    let sqrt_lead = lead.checked_exact_sqrt().ok()??;
    if deg == 0 {
        return Some(UniPoly::constant(sqrt_lead));
    }
    let monic = poly.monic().ok()?;
    let half = deg / 2;
    let mut root = vec![Rat::zero(); half + 1];
    root[half] = Rat::one();
    let two = Rat::from_i64(2);
    for k in (0..half).rev() {
        let mut sum = Rat::zero();
        for i in (k + 1)..half {
            sum = sum
                .checked_add(&root[i].checked_mul(&root[half + k - i]).ok()?)
                .ok()?;
        }
        root[k] = monic
            .coeff(half + k)
            .checked_sub(&sum)
            .ok()?
            .checked_div(&two)
            .ok()?;
    }
    let q = UniPoly::from_coeffs(root).ok()?;
    if q.checked_mul(&q).ok()? != monic {
        return None;
    }
    q.checked_scale(&sqrt_lead).ok()
}

/// Save a nonconstant polynomial once up to a nonzero scalar factor.
/// Keep the original when monic normalization would exceed a numeric budget.
pub(crate) fn add_cut(out: &mut Vec<UniPoly>, poly: UniPoly) {
    if poly.degree().is_some_and(|d| d > 0) {
        let cut = poly.monic().unwrap_or(poly);
        if !out.contains(&cut) {
            out.push(cut);
        }
    }
}

/// Discriminant of a x² + b x + c in the parameter ring.
pub(crate) fn discriminant(c: &UniPoly, b: &UniPoly, a: &UniPoly) -> Option<UniPoly> {
    let four_ac = a
        .checked_mul(c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()
}

/// Linear factors in x on cells where the leading coefficient is nonzero.
/// 4 A P(x) = (2 A x + B - sqrt(D)) (2 A x + B + sqrt(D)).
pub(crate) fn linear_factors(coeffs: &[UniPoly]) -> Option<Vec<[UniPoly; 2]>> {
    match coeffs {
        [] | [_] => Some(Vec::new()),
        [b, a] => Some(vec![[b.clone(), a.clone()]]),
        [c, b, a] => {
            let two_a = a.checked_scale(&Rat::from_i64(2)).ok()?;
            let disc = discriminant(c, b, a)?;
            let d = perfect_square_unipoly(&disc)?;
            Some(vec![
                [b.checked_sub(&d).ok()?, two_a.clone()],
                [b.checked_add(&d).ok()?, two_a],
            ])
        }
        _ => None,
    }
}

/// Split in Q[t][x], without adding a spurious pole where A(t) vanishes.
/// For D=q² a candidate linear divisor is 2Ax+B-q. Strip its content
/// in x before *exact* division of the input, rather than dividing by A
/// at evaluation time. Both factors are polynomials, including at A=0.
pub(crate) fn quadratic_divisors(
    p: &MultiPoly,
    x: &SymbolId,
    exact_sqrt: impl FnOnce(&MultiPoly) -> Option<MultiPoly>,
) -> Option<[[MultiPoly; 2]; 2]> {
    let parts = p.coeffs_in(x);
    let a = parts.get(&2)?;
    let zero = MultiPoly::zero();
    let b = parts.get(&1).unwrap_or(&zero);
    let c = parts.get(&0).unwrap_or(&zero);
    let four_ac = a
        .checked_mul(c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let disc = b.checked_mul(b).ok()?.checked_sub(&four_ac).ok()?;
    let q = exact_sqrt(&disc)?;
    let slope = a.checked_scale(&Rat::from_i64(2)).ok()?;
    let intercept = b.checked_sub(&q).ok()?;
    let common = super::mgcd::poly_gcd_pair(
        &slope.primitive_canonical().ok()?.1,
        &intercept.primitive_canonical().ok()?.1,
    )
    .ok()?;
    let linear = slope
        .checked_mul(&MultiPoly::var(x.clone()))
        .ok()?
        .checked_add(&intercept)
        .ok()?;
    let first = linear
        .exact_div(&common)
        .ok()??
        .primitive_canonical()
        .ok()?
        .1;
    let second = p.exact_div(&first).ok()??;
    let terms = |f: MultiPoly| {
        if f.degree_in(x) != 1 {
            return None;
        }
        let mut v = f.coeffs_in(x);
        Some([v.remove(&0).unwrap_or_else(MultiPoly::zero), v.remove(&1)?])
    };
    Some([terms(first)?, terms(second)?])
}
