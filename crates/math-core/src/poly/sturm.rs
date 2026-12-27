//! Exact distinct real-root counts without polynomial factorization, over `poly::unipoly::UniPoly`.

use core::cmp::Ordering;

use crate::ast::{Expr, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Returns `p / gcd(p, p')`, the square-free part of `p`.
pub(crate) fn square_free_part(p: &UniPoly) -> Result<UniPoly, Unsupported> {
    if p.is_zero() {
        return Ok(UniPoly::zero());
    }
    let derivative = p.derivative()?;
    let gcd = p.checked_gcd(&derivative)?;
    if gcd.is_zero() {
        return Ok(p.clone());
    }
    exact_quotient(p, &gcd)
}

/// Count distinct isolated real roots. For an identity the count is
/// zero. Use poly_has_no_real_roots to prove a nonzero guard instead.
pub(crate) fn real_root_count(p: &UniPoly) -> Result<usize, Unsupported> {
    count(p, None, None)
}

/// Counts distinct real roots of p inside the open interval (low, high).
pub(crate) fn real_root_count_in(p: &UniPoly, low: &Rat, high: &Rat) -> Result<usize, Unsupported> {
    if low >= high {
        return Ok(0);
    }
    count(p, Some(low), Some(high))
}

/// Counts distinct real roots of p inside the open ray (low, +infinity).
pub(crate) fn real_root_count_above(p: &UniPoly, low: &Rat) -> Result<usize, Unsupported> {
    count(p, Some(low), None)
}

fn count(p: &UniPoly, low: Option<&Rat>, high: Option<&Rat>) -> Result<usize, Unsupported> {
    let mut support = square_free_part(p)?;
    for x in [low, high].into_iter().flatten() {
        if support.degree().is_some_and(|degree| degree > 0) && support.eval_rat(x)?.is_zero() {
            let linear = UniPoly::from_coeffs(vec![x.neg_val(), Rat::one()])?;
            support = exact_quotient(&support, &linear)?;
        }
    }
    if support.degree().is_none_or(|d| d == 0) {
        return Ok(0);
    }
    let chain = sturm_chain(support)?;
    let at = |point: Option<&Rat>, left: bool| {
        variations(&chain, |poly| match point {
            Some(x) => sign_at_rat(poly, x),
            None => sign_at(poly, left),
        })
    };
    let left = at(low, true)?;
    let right = at(high, false)?;
    left.checked_sub(right)
        .ok_or(Unsupported::OutOfScope("sturm_variation_order"))
}

fn exact_quotient(p: &UniPoly, d: &UniPoly) -> Result<UniPoly, Unsupported> {
    let (q, r) = p.checked_div_rem(d)?;
    if r.is_zero() {
        Ok(q)
    } else {
        Err(Unsupported::OutOfScope("sturm_nonzero_remainder"))
    }
}

/// Returns true when a multivariate polynomial is a nonzero constant or a
/// univariate polynomial with no real root at all.
pub(crate) fn poly_has_no_real_roots(poly: &MultiPoly) -> bool {
    if poly.is_zero() {
        return false;
    }
    if poly.as_constant().is_some() {
        return true;
    }
    let Some(var) = poly.terms().keys().flat_map(|m| m.keys()).next() else {
        return false;
    };
    let Ok(uni) = UniPoly::from_sparse(poly, var) else {
        return false;
    };
    matches!(real_root_count(&uni), Ok(0))
}

/// Returns true when `expr` is a polynomial with no real root.
pub(crate) fn expr_has_no_real_roots(expr: &Expr) -> bool {
    match MultiPoly::from_expr(expr) {
        Ok(Some(poly)) => poly_has_no_real_roots(&poly),
        _ => false,
    }
}

fn sturm_chain(first: UniPoly) -> Result<Vec<UniPoly>, Unsupported> {
    let derivative = first.derivative()?;
    let mut chain = vec![first, derivative];
    while let Some(last) = chain.last() {
        if last.is_zero() {
            break;
        }
        let previous = chain.len() - 2;
        let (_, remainder) = chain[previous].checked_div_rem(last)?;
        if remainder.is_zero() {
            break;
        }
        chain.push(remainder.checked_neg()?);
    }
    Ok(chain)
}

fn variations<F>(chain: &[UniPoly], sign: F) -> Result<usize, Unsupported>
where
    F: Fn(&UniPoly) -> Result<Ordering, Unsupported>,
{
    let mut previous: Option<Ordering> = None;
    let mut changes = 0usize;
    for poly in chain {
        let current = sign(poly)?;
        if current == Ordering::Equal {
            continue;
        }
        if let Some(previous) = previous
            && previous != current
        {
            changes += 1;
        }
        previous = Some(current);
    }
    Ok(changes)
}

fn sign_at(poly: &UniPoly, negative_infinity: bool) -> Result<Ordering, Unsupported> {
    let Some((degree, lead)) = poly.degree().zip(poly.leading_coeff()) else {
        return Err(Unsupported::OutOfScope("sturm_zero_term"));
    };
    let sign = lead.cmp(&Rat::zero());
    Ok(if negative_infinity && !degree.is_multiple_of(2) {
        sign.reverse()
    } else {
        sign
    })
}

fn sign_at_rat(poly: &UniPoly, value: &Rat) -> Result<Ordering, Unsupported> {
    Ok(poly.eval_rat(value)?.cmp(&Rat::zero()))
}

/// Rational candidates for the independent trace checker. Work directly
/// on an integer grid using Sturm variations. This path does not consume
/// any root, cofactor or multiplicity supplied by factorization.
pub(crate) fn rational_points(p: &UniPoly) -> Option<Vec<Rat>> {
    let square_free = square_free_part(p).ok()?;
    if square_free.degree()? == 0 {
        return Some(vec![]);
    }
    let (_, coeffs) = square_free.primitive_int_coeffs().ok()?;
    let (d, tail) = coeffs.split_last()?;
    // The primitive leading coefficient d is positive. Each candidate
    // has the form k/d. Cauchy's bound puts every k strictly inside
    // (-bound,bound), even if the only root is zero.
    let bound = d.checked_add(&tail.iter().map(Int::abs).max()?).ok()?;
    let chain = sturm_chain(square_free).ok()?;
    let left = variations(&chain, |q| sign_at(q, true)).ok()?;
    let right = variations(&chain, |q| sign_at(q, false)).ok()?;
    let mut stack = vec![(bound.neg_val(), left, bound, right)];
    let mut found = Vec::new();
    let mut probes = 4_096usize;
    while let Some((lo, a, hi, b)) = stack.pop() {
        if a == b {
            continue;
        }
        let mid = lo
            .checked_add(&hi)
            .ok()?
            .checked_div_euclid(&Int::from_i64(2))
            .ok()?;
        if mid <= lo {
            continue;
        }
        probes = probes.checked_sub(1)?;
        let q = Rat::new(mid.clone(), d.clone()).ok()?;
        let changes = variations(&chain, |f| sign_at_rat(f, &q)).ok()?;
        if !(b..=a).contains(&changes) {
            return None;
        }
        // At a simple zero, variation at the zero equals its right
        // limit. Remove this hit from the left subinterval count.
        let hit = chain.first()?.eval_rat(&q).ok()?.is_zero();
        let before = changes + usize::from(hit);
        if before > a {
            return None;
        }
        if hit {
            found.push(q)
        }
        if a > before {
            stack.push((lo, a, mid.clone(), before));
        }
        if changes > b {
            stack.push((mid, changes, hi, b));
        }
    }
    found.sort();
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::SymbolId;

    #[test]
    fn only_a_single_rational_point_can_be_substituted() -> Result<(), Unsupported> {
        let a = SymbolId::new("a");
        let p = MultiPoly::var(a.clone());
        let shifted = p.checked_add(&MultiPoly::constant(Rat::from_i64(2)))?;
        for power in 1..=8 {
            let at = shifted.checked_pow(power)?;
            assert_eq!(at.single_zero(), Some((a.clone(), Rat::from_i64(-2))));
            assert!(!poly_has_no_real_roots(&at));
        }
        let mixed = shifted
            .checked_pow(2)?
            .checked_add(&MultiPoly::var(SymbolId::new("b")))?;
        assert!(UniPoly::from_sparse(&mixed, &a).is_err());
        assert!(!poly_has_no_real_roots(&mixed));
        assert_eq!(mixed.single_zero(), None);
        assert_eq!(p.checked_mul(&shifted)?.single_zero(), None);
        assert!(!poly_has_no_real_roots(&MultiPoly::zero()));
        Ok(())
    }

    #[test]
    fn open_cuts_exclude_repeated_endpoints_once() -> Result<(), Unsupported> {
        let mut p = UniPoly::one();
        for r in [-2, -2, -2, 0, 1, 1, 3, 3] {
            p = p.checked_mul(&UniPoly::from_coeffs(vec![Rat::from_i64(-r), Rat::one()])?)?;
        }
        let roots = [-2, 0, 1, 3];
        assert_eq!(real_root_count(&p)?, roots.len());
        for l in -4..=4 {
            let lo = Rat::from_i64(l);
            assert_eq!(
                real_root_count_above(&p, &lo)?,
                roots.iter().filter(|&&r| l < r).count()
            );
            for h in -4..=4 {
                let hi = Rat::from_i64(h);
                assert_eq!(
                    real_root_count_in(&p, &lo, &hi)?,
                    roots.iter().filter(|&&r| l < r && r < h).count()
                );
            }
        }
        Ok(())
    }

    #[test]
    fn an_unknown_sign_is_not_a_zero_in_a_variation_count() -> Result<(), Unsupported> {
        let p = UniPoly::from_coeffs(vec![Rat::one(), Rat::zero(), Rat::one()])?;
        let high = Rat::from_i64(2)
            .checked_pow(32768)
            .map_err(crate::canon::eval::to_unsupported)?;
        assert!(p.eval_rat(&high).is_err());
        assert!(variations(&[p], |poly| sign_at_rat(poly, &high)).is_err());
        Ok(())
    }
}
