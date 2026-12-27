//! Univariate polynomial exact `RadNum` root extraction over `Q(sqrt(d))`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ir::RadNum;
use super::num::{certified_poly_roots, cmp_rad};

/// Exact real roots of polynomial `cs` (low-to-high over `Q(sqrt(d))`) as `RadNum`s.
pub(super) fn poly_rad_roots(cs: &[QuadSurd]) -> Option<Vec<RadNum>> {
    let mut end = cs.len();
    while end > 0 && cs[end - 1].is_zero() {
        end -= 1;
    }
    let cs = &cs[..end];
    if cs.len() <= 1 {
        return Some(Vec::new());
    }
    if cs[0].is_zero() {
        let mut out = poly_rad_roots(&cs[1..])?;
        out.push(RadNum::from_rat(&Rat::zero()));
        return Some(out);
    }
    match cs.len() - 1 {
        1 => {
            let root = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&cs[0])
                .ok()?
                .checked_div(&cs[1])
                .ok()?;
            Some(vec![RadNum::from_surd(root)])
        }
        2 => quad_rad_roots(&cs[2], &cs[1], &cs[0]),
        4 if cs[1].is_zero() && cs[3].is_zero() => biquad_rad_roots(&cs[4], &cs[2], &cs[0]),
        3 | 4 if cs.iter().all(|c| c.b().is_zero()) => {
            let uni = UniPoly::from_coeffs(cs.iter().map(|c| c.a().clone()).collect()).ok()?;
            let roots = certified_poly_roots(&uni)?;
            Some(roots.into_iter().map(RadNum::from_surd).collect())
        }
        _ => None,
    }
}

fn quad_rad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<RadNum>> {
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let ds = disc.sign_real().ok()?;
    if ds == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(a).ok()?;
    let neg_b = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    let base = neg_b.checked_div(&two_a).ok()?;
    if ds == Ordering::Equal {
        return Some(vec![RadNum::from_surd(base)]);
    }
    let step = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
    let neg_step = QuadSurd::from_rat(&Rat::zero()).checked_sub(&step).ok()?;
    Some(vec![
        RadNum::new(base.clone(), neg_step, disc.clone())?,
        RadNum::new(base, step, disc)?,
    ])
}

fn biquad_rad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<RadNum>> {
    let us = quad_rad_roots(a, b, c)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let mut out = Vec::new();
    for u in us {
        let su = cmp_rad(&u, &RadNum::from_rat(&Rat::zero()))?;
        if su == Ordering::Less {
            continue;
        }
        if su == Ordering::Equal {
            out.push(RadNum::from_rat(&Rat::zero()));
            continue;
        }
        let u_s = u.as_surd()?;
        out.push(RadNum::new(zero.clone(), neg_one.clone(), u_s.clone())?);
        out.push(RadNum::new(zero.clone(), one.clone(), u_s.clone())?);
    }
    Some(out)
}
