//! Polynomial root extraction, affine substitution, and Sturm cofactor checks
//! for checked rational logarithmic expressions `P(t) / Q(t)` in `math-algebra`.
use super::super::exp::poly::{cauchy_bound, divide_root, inv_cauchy_bound};
use super::super::same_base::real_root_count;
use super::super::{Budget, Error, Poly, Q, Result};
use malachite::base::num::arithmetic::traits::Gcd;

pub(super) const MAX_LOG_DEG: usize = 12;
pub(super) const MAX_LOG_ROOT_DEN: u32 = 16;
pub(super) const MAX_LOG_ROOT_NUM: i64 = 32;
pub(super) const MAX_LOG_MERGE_EXP: i64 = 16;
pub(super) const MAX_LOG_ALIGN_EXP: u32 = 8;
pub(super) const MAX_LOG_BITS: usize = 256;
pub(super) const MAX_LOG_GUARDS: usize = 32;

/// `(rational_roots: Vec<((p, q), multiplicity)>, remaining_cofactor_sign)`
pub(super) type LogFactor = (Vec<((i64, u32), usize)>, i8);

pub(super) fn poly_bits_ok(p: &Poly) -> bool {
    p.degree().unwrap_or(0) <= MAX_LOG_DEG
        && p.coefficients().iter().all(|c| c.bits() <= MAX_LOG_BITS)
}

pub(super) fn push_guard(guards: &mut Vec<Poly>, p: &Poly, b: &mut Budget) -> Result<bool> {
    if p.is_zero() {
        return Ok(false);
    }
    if p.is_constant() {
        return Ok(true);
    }
    let sf = p.square_free(b)?;
    let lead = sf.leading().ok_or(Error::Invariant("zero guard"))?;
    let monic = sf.scale(&Q::one().div(lead, b)?, b)?;
    if !poly_bits_ok(&monic) {
        return Err(Error::Unsupported("logarithmic guard degree/bit budget"));
    }
    if !guards.contains(&monic) {
        if guards.len() >= MAX_LOG_GUARDS {
            return Err(Error::Unsupported("logarithmic guard count limit"));
        }
        b.reserve(64)?;
        guards.push(monic);
    }
    Ok(true)
}

const MAX_EXACT_LOG_ROOT_NUM: i64 = 256;

fn push_exact_root(roots: &mut Vec<((i64, u32), usize)>, r: &Q, mult: usize) -> bool {
    let Some((p, q)) = r.exponent() else {
        return false;
    };
    if q == 0 || q > MAX_LOG_ROOT_DEN || p.unsigned_abs() > MAX_EXACT_LOG_ROOT_NUM as u64 {
        return false;
    }
    roots.push(((p, q), mult));
    true
}

fn factor_low_deg(
    rem: &mut Poly,
    roots: &mut Vec<((i64, u32), usize)>,
    b: &mut Budget,
) -> Result<bool> {
    let deg = rem.degree().unwrap_or(0);
    if deg == 1 {
        let a = rem.coefficient(1);
        let r = rem.coefficient(0).neg().div(&a, b)?;
        if !push_exact_root(roots, &r, 1) {
            return Ok(false);
        }
        *rem = Poly::constant(a);
        return Ok(true);
    }
    if deg == 2 {
        let (c, lin, a) = (rem.coefficient(0), rem.coefficient(1), rem.coefficient(2));
        let four_ac = Q::from(4).mul(&a, b)?.mul(&c, b)?;
        let disc = lin.mul(&lin, b)?.sub(&four_ac, b)?;
        if disc.sign().is_lt() {
            return Ok(true);
        }
        let two_a = a.mul(&Q::from(2), b)?;
        if disc.is_zero() {
            let r = lin.neg().div(&two_a, b)?;
            if !push_exact_root(roots, &r, 2) {
                return Ok(false);
            }
            *rem = Poly::constant(a);
            return Ok(true);
        }
        let Some(s) = disc.exact_root(2, b)? else {
            return Ok(false);
        };
        let r1 = lin.neg().add(&s, b)?.div(&two_a, b)?;
        let r2 = lin.neg().sub(&s, b)?.div(&two_a, b)?;
        if !push_exact_root(roots, &r1, 1) || !push_exact_root(roots, &r2, 1) {
            return Ok(false);
        }
        *rem = Poly::constant(a);
    }
    Ok(true)
}

fn scan_high_deg_roots(
    rem: &mut Poly,
    roots: &mut Vec<((i64, u32), usize)>,
    b: &mut Budget,
) -> Result<()> {
    let upper = cauchy_bound(rem, b)?;
    let lower = inv_cauchy_bound(rem, b)?;
    for q in 1..=MAX_LOG_ROOT_DEN {
        if rem.degree().unwrap_or(0) <= 2 {
            break;
        }
        for p_abs in 1..=MAX_LOG_ROOT_NUM {
            if rem.degree().unwrap_or(0) <= 2 {
                break;
            }
            if p_abs.unsigned_abs().gcd(u64::from(q)) != 1 {
                continue;
            }
            let r_pos = Q::ratio(p_abs, i64::from(q))?;
            if r_pos > upper || r_pos < lower {
                continue;
            }
            b.work(1)?;
            let (next, mp) = divide_root(std::mem::replace(rem, Poly::zero()), &r_pos, b)?;
            *rem = next;
            if mp > 0 {
                roots.push(((p_abs, q), mp));
            }
            if rem.degree().unwrap_or(0) > 2 {
                let r_neg = r_pos.neg();
                let (next, mn) = divide_root(std::mem::replace(rem, Poly::zero()), &r_neg, b)?;
                *rem = next;
                if mn > 0 {
                    roots.push(((-p_abs, q), mn));
                }
            }
        }
    }
    Ok(())
}

/// Extracts all rational roots `p/q` with `1 <= q <= MAX_LOG_ROOT_DEN` and
/// `|p| <= MAX_LOG_ROOT_NUM` (or exact linear/quadratic roots with `|p| <= 256`),
/// then verifies via Sturm on `(-inf, +inf)` that the cofactor has zero real roots.
pub(in crate::lower) fn factor_log_poly(p: &Poly, b: &mut Budget) -> Result<Option<LogFactor>> {
    if p.is_zero() {
        return Ok(None);
    }
    let mut roots = Vec::new();
    let (mut rem, m0) = divide_root(p.clone(), &Q::zero(), b)?;
    if m0 > 0 {
        roots.push(((0, 1), m0));
    }
    if rem.degree().unwrap_or(0) > 2 {
        scan_high_deg_roots(&mut rem, &mut roots, b)?;
    }
    if !factor_low_deg(&mut rem, &mut roots, b)? {
        return Ok(None);
    }
    if rem.degree().unwrap_or(0) > 2 {
        if rem.degree().unwrap_or(0) % 2 == 1 {
            return Ok(None);
        }
        let sf = rem.square_free(b)?;
        if real_root_count(&sf, b)? > 0 {
            return Ok(None);
        }
    }
    let rem_sign = match rem.leading().ok_or(Error::Invariant("zero poly"))?.sign() {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    };
    Ok(Some((roots, rem_sign)))
}

/// Evaluates `P((p * t + k) / q)` as `Q(t)` in `Q[t]` (degree unchanged, exact).
pub(in crate::lower) fn subst_affine(
    poly: &Poly,
    p: i64,
    k: i64,
    q: u32,
    b: &mut Budget,
) -> Result<Option<Poly>> {
    if poly.is_zero() || poly.is_constant() {
        return Ok(Some(poly.clone()));
    }
    if poly.degree().unwrap_or(0) > MAX_LOG_DEG || p == 0 || q == 0 {
        return Ok(None);
    }
    let lin = Poly::from_coefficients(vec![Q::ratio(k, i64::from(q))?, Q::ratio(p, i64::from(q))?]);
    let mut acc = Poly::zero();
    for c in poly.coefficients().iter().rev() {
        acc = acc.mul(&lin, b)?.add(&Poly::constant(c.clone()), b)?;
        if !poly_bits_ok(&acc) {
            return Ok(None);
        }
    }
    Ok(Some(acc))
}
