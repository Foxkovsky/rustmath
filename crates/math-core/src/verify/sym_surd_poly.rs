//! Independent TCB verification for higher-degree parametric equations (`deg 3..=6`)
//! and univariate interval sign certification over `Q[params]`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{BaseSet, Domain, Root, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{Sign, SymQuadSurd};
use super::sym_surd_check::{discriminant, nonzero, sign_of};

type PolyInX = Vec<MultiPoly>;

fn param_sign(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    sign_of(domain, poly)
        .or_else(|| super::sym_surd_interval::sign_under_domain_ineqs(domain, poly))
}

fn param_nonzero(domain: &Domain, poly: &MultiPoly) -> bool {
    nonzero(domain, poly)
        || matches!(
            super::sym_surd_interval::sign_under_domain_ineqs(domain, poly),
            Some(Sign::Positive | Sign::Negative | Sign::NonZero)
        )
}

/// Verifies completeness and pairwise distinctness for a degree `3..=6` parametric root set.
pub(super) fn check_higher_roots(
    domain: &Domain,
    coeffs: &BTreeMap<u32, MultiPoly>,
    roots: &[Root],
    values: &[SymQuadSurd],
    zeros: &[MultiPoly],
) -> Result<(), VerifyFailure> {
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    if !(3..=6).contains(&degree) || roots.is_empty() {
        return Err(VerifyFailure::VietaMismatch);
    }
    let lead = coeffs.get(&degree).cloned().unwrap_or_else(MultiPoly::zero);
    if !param_nonzero(domain, &lead) {
        return Err(VerifyFailure::NonZeroResidual);
    }
    // Pairwise distinctness on distinct root entries (using unique values per Root).
    let unique: Vec<&SymQuadSurd> = unique_root_values(roots, values)?;
    for i in 0..unique.len() {
        for j in (i + 1)..unique.len() {
            if !surds_distinct(domain, unique[i], unique[j], zeros) {
                return Err(VerifyFailure::VietaMismatch);
            }
        }
    }
    let q_poly =
        build_factor_product(domain, roots, &unique).ok_or(VerifyFailure::VietaMismatch)?;
    let p_poly = dense_poly(coeffs, usize::try_from(degree).unwrap_or(0));
    let (cofactor, rem) = pseudo_div_rem(&p_poly, &q_poly).ok_or(VerifyFailure::VietaMismatch)?;
    if !rem.iter().all(|c| zero_mod(c, zeros)) {
        return Err(VerifyFailure::VietaMismatch);
    }
    if cofactor_has_no_real_roots(domain, &cofactor, &unique, zeros) {
        Ok(())
    } else {
        Err(VerifyFailure::VietaMismatch)
    }
}

/// Certifies `NoSolution` for a degree-4 (or shifted even) parametric polynomial.
pub(super) fn higher_no_solution(
    domain: &Domain,
    coeffs: &BTreeMap<u32, MultiPoly>,
    zeros: &[MultiPoly],
) -> bool {
    if domain.base_set != BaseSet::Real || *coeffs.keys().next_back().unwrap_or(&0) != 4 {
        return false;
    }
    let get = |k: u32| coeffs.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
    let (a, b, c, d, e) = (get(4), get(3), get(2), get(1), get(0));
    if zero_mod(&b, zeros) && zero_mod(&d, zeros) {
        return even_quartic_no_real_roots(domain, &a, &c, &e);
    }
    shifted_even_quartic_no_real_roots(domain, &a, &b, &c, &d, &e, zeros).unwrap_or(false)
}

fn shifted_even_quartic_no_real_roots(
    domain: &Domain,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    d: &MultiPoly,
    e: &MultiPoly,
    zeros: &[MultiPoly],
) -> Option<bool> {
    let (a_c, b_c) = (a.as_constant()?.clone(), b.as_constant()?.clone());
    if a_c.is_zero() {
        return Some(false);
    }
    let s = b_c
        .checked_div(&a_c.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let s2 = s.checked_mul(&s).ok()?;
    let s3 = s2.checked_mul(&s).ok()?;
    let s4 = s2.checked_mul(&s2).ok()?;
    let k3 = b_c
        .checked_mul(&s2)
        .ok()?
        .checked_mul(&Rat::from_i64(3))
        .ok()?;
    let k4 = a_c
        .checked_mul(&s3)
        .ok()?
        .checked_mul(&Rat::from_i64(4))
        .ok()?;
    let lin = d
        .checked_sub(
            &c.checked_scale(&s.checked_mul(&Rat::from_i64(2)).ok()?)
                .ok()?,
        )
        .ok()?
        .checked_add(&MultiPoly::constant(k3))
        .ok()?
        .checked_sub(&MultiPoly::constant(k4))
        .ok()?;
    if !zero_mod(&lin, zeros) {
        return Some(false);
    }
    let p = c
        .checked_sub(&MultiPoly::constant(
            a_c.checked_mul(&s2)
                .ok()?
                .checked_mul(&Rat::from_i64(6))
                .ok()?,
        ))
        .ok()?;
    let q = e
        .checked_sub(&d.checked_scale(&s).ok()?)
        .ok()?
        .checked_add(&c.checked_scale(&s2).ok()?)
        .ok()?
        .checked_sub(&MultiPoly::constant(
            a_c.checked_mul(&s4)
                .ok()?
                .checked_mul(&Rat::from_i64(3))
                .ok()?,
        ))
        .ok()?;
    Some(even_quartic_no_real_roots(domain, a, &p, &q))
}

fn unique_root_values<'a>(
    roots: &[Root],
    values: &'a [SymQuadSurd],
) -> Result<Vec<&'a SymQuadSurd>, VerifyFailure> {
    let mut out = Vec::with_capacity(roots.len());
    let mut offset = 0usize;
    for r in roots {
        if r.multiplicity == 0 || offset >= values.len() {
            return Err(VerifyFailure::VietaMismatch);
        }
        out.push(&values[offset]);
        offset += usize::from(r.multiplicity);
    }
    if offset != values.len() {
        return Err(VerifyFailure::VietaMismatch);
    }
    Ok(out)
}

fn surds_distinct(domain: &Domain, u: &SymQuadSurd, v: &SymQuadSurd, zeros: &[MultiPoly]) -> bool {
    if let Ok(diff) = u.checked_sub(v) {
        if diff.is_zero_mod(zeros).unwrap_or(false) {
            return false;
        }
        if diff.b().is_zero() {
            return param_nonzero(domain, diff.a());
        }
        if diff.a().is_zero() {
            return param_nonzero(domain, diff.b())
                && diff
                    .radicand()
                    .is_some_and(|d| param_sign(domain, d) == Some(Sign::Positive));
        }
        if let Some(d) = diff.radicand()
            && let (Ok(a2), Ok(b2d)) = (
                diff.a().checked_mul(diff.a()),
                diff.b()
                    .checked_mul(diff.b())
                    .and_then(|b2| b2.checked_mul(d)),
            )
            && let Ok(norm) = a2.checked_sub(&b2d)
            && param_nonzero(domain, &norm)
        {
            return true;
        }
        return false;
    }
    // Different radicands: handle pure `±(b/den)*sqrt(d)` surds cleanly.
    if u.a().is_zero()
        && v.a().is_zero()
        && let (Some(du), Some(dv)) = (u.radicand(), v.radicand())
        && param_sign(domain, du) == Some(Sign::Positive)
        && param_sign(domain, dv) == Some(Sign::Positive)
    {
        let Ok(lhs) = u
            .b()
            .checked_mul(u.b())
            .and_then(|t| t.checked_mul(v.den()))
            .and_then(|t| t.checked_mul(v.den()))
            .and_then(|t| t.checked_mul(du))
        else {
            return false;
        };
        let Ok(rhs) = v
            .b()
            .checked_mul(v.b())
            .and_then(|t| t.checked_mul(u.den()))
            .and_then(|t| t.checked_mul(u.den()))
            .and_then(|t| t.checked_mul(dv))
        else {
            return false;
        };
        if let Ok(delta) = lhs.checked_sub(&rhs)
            && param_nonzero(domain, &delta)
        {
            return true;
        }
    }
    false
}

fn build_factor_product(
    domain: &Domain,
    roots: &[Root],
    values: &[&SymQuadSurd],
) -> Option<PolyInX> {
    let mut used = vec![false; roots.len()];
    let mut acc = vec![MultiPoly::one()];
    for i in 0..roots.len() {
        if used[i] {
            continue;
        }
        let v = values[i];
        let m = roots[i].multiplicity;
        if v.b().is_zero() {
            used[i] = true;
            let lin = vec![v.a().checked_neg().ok()?, v.den().clone()];
            acc = mul_poly_pow(&acc, &lin, m)?;
        } else {
            let d = v.radicand()?;
            if param_sign(domain, d) != Some(Sign::Positive) {
                return None;
            }
            let conj_idx = ((i + 1)..roots.len()).find(|&j| {
                !used[j] && roots[j].multiplicity == m && are_conjugates(v, values[j])
            })?;
            used[i] = true;
            used[conj_idx] = true;
            // (den*x - a)^2 - b^2 * d
            let den = v.den();
            let a = v.a();
            let b = v.b();
            let c2 = den.checked_mul(den).ok()?;
            let c1 = MultiPoly::constant(Rat::from_i64(-2))
                .checked_mul(den)
                .ok()?
                .checked_mul(a)
                .ok()?;
            let c0 = a
                .checked_mul(a)
                .ok()?
                .checked_sub(&b.checked_mul(b).ok()?.checked_mul(d).ok()?)
                .ok()?;
            acc = mul_poly_pow(&acc, &vec![c0, c1, c2], m)?;
        }
    }
    Some(acc)
}

fn are_conjugates(u: &SymQuadSurd, v: &SymQuadSurd) -> bool {
    let (Some(du), Some(dv)) = (u.radicand(), v.radicand()) else {
        return false;
    };
    if du != dv {
        return false;
    }
    let Ok(sum) = u.checked_add(v) else {
        return false;
    };
    let Ok(prod) = u.checked_mul(v) else {
        return false;
    };
    sum.b().is_zero() && prod.b().is_zero()
}

fn cofactor_has_no_real_roots(
    domain: &Domain,
    cofactor: &PolyInX,
    unique: &[&SymQuadSurd],
    zeros: &[MultiPoly],
) -> bool {
    let deg = effective_deg(cofactor, zeros);
    match deg {
        0 => true,
        2 => {
            let (a, b, c) = (&cofactor[2], &cofactor[1], &cofactor[0]);
            discriminant(a, b, c)
                .ok()
                .is_some_and(|d| param_sign(domain, &d) == Some(Sign::Negative))
        }
        4 => {
            if zero_mod(&cofactor[3], zeros)
                && zero_mod(&cofactor[1], zeros)
                && even_quartic_no_real_roots(domain, &cofactor[4], &cofactor[2], &cofactor[0])
            {
                return true;
            }
            bicubic_cofactor_valid(domain, cofactor, unique, zeros)
        }
        _ => false,
    }
}

fn even_quartic_no_real_roots(
    domain: &Domain,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> bool {
    let (sa, sb, sc) = (
        param_sign(domain, a),
        param_sign(domain, b),
        param_sign(domain, c),
    );
    let same_pos = sa == Some(Sign::Positive)
        && sc == Some(Sign::Positive)
        && (matches!(sb, Some(Sign::Zero | Sign::Positive | Sign::NonNegative))
            || discriminant(a, b, c)
                .ok()
                .is_some_and(|d| param_sign(domain, &d) == Some(Sign::Negative)));
    let same_neg = sa == Some(Sign::Negative)
        && sc == Some(Sign::Negative)
        && (matches!(sb, Some(Sign::Zero | Sign::Negative | Sign::NonPositive))
            || discriminant(a, b, c)
                .ok()
                .is_some_and(|d| param_sign(domain, &d) == Some(Sign::Negative)));
    same_pos || same_neg
}

fn bicubic_cofactor_valid(
    domain: &Domain,
    cofactor: &PolyInX,
    unique: &[&SymQuadSurd],
    zeros: &[MultiPoly],
) -> bool {
    let rats: Vec<&SymQuadSurd> = unique
        .iter()
        .copied()
        .filter(|v| v.b().is_zero() && nonzero(domain, v.a()) && nonzero(domain, v.den()))
        .collect();
    let lead_r = &cofactor[4];
    for i in 0..rats.len() {
        for j in i..rats.len() {
            let (u, v) = (rats[i], rats[j]);
            let Some(p1) = cyclotomic_quad(u) else {
                continue;
            };
            let Some(p2) = cyclotomic_quad(v) else {
                continue;
            };
            let Some(prod) = poly_mul(&p1, &p2) else {
                continue;
            };
            let Some(lead_p) = prod.get(4) else {
                continue;
            };
            let ok = (0..=4).all(|k| {
                let lhs = cofactor[k].checked_mul(lead_p).ok();
                let rhs = prod[k].checked_mul(lead_r).ok();
                matches!((lhs, rhs), (Some(l), Some(r)) if l.checked_sub(&r).ok().is_some_and(|d| zero_mod(&d, zeros)))
            });
            if ok {
                return true;
            }
        }
    }
    false
}

fn cyclotomic_quad(r: &SymQuadSurd) -> Option<PolyInX> {
    let d = r.den();
    let a = r.a();
    Some(vec![
        a.checked_mul(a).ok()?,
        a.checked_mul(d).ok()?,
        d.checked_mul(d).ok()?,
    ])
}

fn dense_poly(coeffs: &BTreeMap<u32, MultiPoly>, deg: usize) -> PolyInX {
    (0..=deg)
        .map(|k| {
            coeffs
                .get(&(u32::try_from(k).unwrap_or(u32::MAX)))
                .cloned()
                .unwrap_or_else(MultiPoly::zero)
        })
        .collect()
}

fn effective_deg(poly: &PolyInX, zeros: &[MultiPoly]) -> usize {
    for i in (0..poly.len()).rev() {
        if !zero_mod(&poly[i], zeros) {
            return i;
        }
    }
    0
}

fn poly_mul(a: &PolyInX, b: &PolyInX) -> Option<PolyInX> {
    let mut out = vec![MultiPoly::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            out[i + j] = out[i + j].checked_add(&ca.checked_mul(cb).ok()?).ok()?;
        }
    }
    Some(out)
}

fn mul_poly_pow(base: &PolyInX, factor: &PolyInX, mult: u8) -> Option<PolyInX> {
    let mut acc = base.clone();
    for _ in 0..mult {
        acc = poly_mul(&acc, factor)?;
    }
    Some(acc)
}

fn pseudo_div_rem(p: &PolyInX, q: &PolyInX) -> Option<(PolyInX, PolyInX)> {
    let dq = q.len().checked_sub(1)?;
    let dp = p.len().checked_sub(1)?;
    if dp < dq {
        return None;
    }
    let lead_q = q[dq].clone();
    if lead_q.is_zero() {
        return None;
    }
    let mut rem = p.clone();
    let mut quot = vec![MultiPoly::zero(); dp - dq + 1];
    for shift in (0..=(dp - dq)).rev() {
        let lead_r = rem[shift + dq].clone();
        for c in &mut rem {
            *c = c.checked_mul(&lead_q).ok()?;
        }
        for c in &mut quot {
            *c = c.checked_mul(&lead_q).ok()?;
        }
        quot[shift] = lead_r.clone();
        for j in 0..=dq {
            let sub = lead_r.checked_mul(&q[j]).ok()?;
            rem[shift + j] = rem[shift + j].checked_sub(&sub).ok()?;
        }
    }
    Some((quot, rem))
}

fn zero_mod(poly: &MultiPoly, zeros: &[MultiPoly]) -> bool {
    super::zero_simplify::poly_zero_mod(poly, zeros)
}
