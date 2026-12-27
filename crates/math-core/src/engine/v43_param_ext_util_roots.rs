//! Certified root extraction, surd cell sampling, and Sturm utilities for `v43_param_ext`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::sturm::real_root_count;
use crate::poly::unipoly::UniPoly;

/// Extracts ALL distinct real roots of `poly` as `QuadSurd`s, certified via Sturm.
pub(super) fn certified_uni_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let expected = real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let sorted = extract_known_roots(poly)?;
    (sorted.len() == expected).then_some(sorted)
}

/// Extracts rational and quadratic/biquadratic real roots even when irreducible higher factors remain.
pub(super) fn extract_known_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return Some(Vec::new());
    }
    let mut rem = poly.monic().ok()?;
    let mut roots = Vec::new();
    while rem.degree().is_some_and(|d| d >= 1) && rem.coeff(0).is_zero() {
        roots.push(QuadSurd::from_rat(&Rat::zero()));
        let x_poly = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
        rem = rem.checked_div_rem(&x_poly).ok()?.0;
    }
    extract_rat_roots(&mut rem, &mut roots)?;
    extract_quad_or_biquad_roots(&mut rem, &mut roots)?;
    sort_surds(roots)
}

fn extract_rat_roots(rem: &mut UniPoly, out: &mut Vec<QuadSurd>) -> Option<()> {
    for _ in 0..12 {
        if rem.degree().is_none_or(|d| d == 0) {
            break;
        }
        let Some(r) = find_one_rat_root(rem) else {
            break;
        };
        out.push(QuadSurd::from_rat(&r));
        let lin = UniPoly::from_coeffs(vec![r.neg_val(), Rat::one()]).ok()?;
        while rem.degree().is_some_and(|d| d >= 1) && rem.eval_rat(&r).ok()?.is_zero() {
            *rem = rem.checked_div_rem(&lin).ok()?.0;
        }
    }
    Some(())
}

fn find_one_rat_root(p: &UniPoly) -> Option<Rat> {
    let (_, ints) = p.primitive_int_coeffs().ok()?;
    let c0 = ints.first()?.abs().to_i64()?;
    let cn = ints.last()?.abs().to_i64()?;
    if c0 == 0 {
        return Some(Rat::zero());
    }
    let num_divs = small_divisors(c0)?;
    let den_divs = small_divisors(cn)?;
    for &n in &num_divs {
        for &d in &den_divs {
            for sign in [1_i64, -1] {
                let cand = Rat::new(Int::from_i64(sign * n), Int::from_i64(d)).ok()?;
                if p.eval_rat(&cand).ok()?.is_zero() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

fn small_divisors(n: i64) -> Option<Vec<i64>> {
    if n <= 0 || n > 100_000 {
        return None;
    }
    let mut out = Vec::new();
    let mut d = 1_i64;
    while d * d <= n {
        if n % d == 0 {
            out.push(d);
            if d * d != n {
                out.push(n / d);
            }
            if out.len() > 64 {
                return None;
            }
        }
        d += 1;
    }
    Some(out)
}

fn extract_quad_or_biquad_roots(rem: &mut UniPoly, out: &mut Vec<QuadSurd>) -> Option<()> {
    match rem.degree() {
        None | Some(0) => Some(()),
        Some(1) => {
            let r = rem.coeff(0).neg_val().checked_div(&rem.coeff(1)).ok()?;
            out.push(QuadSurd::from_rat(&r));
            *rem = UniPoly::one();
            Some(())
        }
        Some(2) => {
            let (a, b, c) = (rem.coeff(2), rem.coeff(1), rem.coeff(0));
            let disc = b
                .checked_mul(&b)
                .ok()?
                .checked_sub(
                    &Rat::from_i64(4)
                        .checked_mul(&a)
                        .ok()?
                        .checked_mul(&c)
                        .ok()?,
                )
                .ok()?;
            if !disc.is_negative() {
                let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
                let two_a = QuadSurd::from_rat(&a.checked_mul(&Rat::from_i64(2)).ok()?);
                let nb = QuadSurd::from_rat(&b.neg_val());
                out.push(nb.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?);
                out.push(nb.checked_add(&sd).ok()?.checked_div(&two_a).ok()?);
            }
            *rem = UniPoly::one();
            Some(())
        }
        Some(4) if rem.coeff(1).is_zero() && rem.coeff(3).is_zero() => {
            let q = UniPoly::from_coeffs(vec![rem.coeff(0), rem.coeff(2), rem.coeff(4)]).ok()?;
            for y in certified_uni_roots(&q)? {
                if y.b().is_zero() && !y.a().is_negative() {
                    let s = QuadSurd::from_sqrt_rat(y.a()).ok()?;
                    out.push(QuadSurd::from_rat(&Rat::zero()).checked_sub(&s).ok()?);
                    out.push(s);
                }
            }
            *rem = UniPoly::one();
            Some(())
        }
        _ => Some(()),
    }
}

pub(super) fn sort_surds(mut vals: Vec<QuadSurd>) -> Option<Vec<QuadSurd>> {
    for i in 1..vals.len() {
        let mut j = i;
        while j > 0 {
            if vals[j - 1].cmp_real(&vals[j]).ok()? != Ordering::Greater {
                break;
            }
            vals.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut deduped = Vec::with_capacity(vals.len());
    for v in vals {
        let same = deduped
            .last()
            .is_some_and(|prev: &QuadSurd| prev.cmp_real(&v).ok() == Some(Ordering::Equal));
        if !same {
            deduped.push(v);
        }
    }
    Some(deduped)
}

pub(super) use crate::canon::interval::samples::{
    between as between_rat, floor_surd, open_cells as surd_cell_samples,
};

/// Counts distinct real roots of `poly` in the open interval `(lo, hi)` via Sturm.
pub(super) fn sturm_roots_in_open(poly: &UniPoly, lo: &Rat, hi: &Rat) -> Option<usize> {
    crate::poly::sturm::real_root_count_in(poly, lo, hi).ok()
}

/// Returns `true` iff two polynomials have the exact same real root set in `R`.
pub(super) fn polys_same_real_roots(p: &UniPoly, q: &UniPoly) -> Option<bool> {
    if p.is_zero() || q.is_zero() {
        return Some(p.is_zero() && q.is_zero());
    }
    let rp = crate::poly::sturm::square_free_part(p).ok()?;
    let rq = crate::poly::sturm::square_free_part(q).ok()?;
    let g = rp.checked_gcd(&rq).ok()?;
    let dp = rp.checked_div_rem(&g).ok()?.0;
    let dq = rq.checked_div_rem(&g).ok()?.0;
    Some(real_root_count(&dp).ok()? == 0 && real_root_count(&dq).ok()? == 0)
}
