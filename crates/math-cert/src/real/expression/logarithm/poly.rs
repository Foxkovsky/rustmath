//! Polynomial guards and affine substitution for logarithms.
use super::super::super::arithmetic::{P, constant};
use super::super::exp::poly::{MAX_EXP_BITS, poly_deg, rat_pow_checked};
use super::super::same_base::monic;
use super::super::{CertError, Meter, Q, Result};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) const MAX_LOG_DEG: usize = 12;
pub(super) const MAX_LOG_MERGE_EXP: i64 = 16;
pub(super) const MAX_LOG_ALIGN_EXP: u32 = 8;
pub(super) const MAX_LOG_GUARDS: usize = 32;

/// Builds a canonical reduced rational from `(num, den)` (`den != 0`).
pub(super) fn reduced_rat(num: i64, den: i64, bits: u64) -> Result<Q> {
    if den == 0 {
        return Err(CertError::NonCanonicalRational);
    }
    if num == 0 {
        return Ok(Q::zero());
    }
    let (n, d) = if den < 0 {
        (
            num.checked_neg().ok_or(CertError::BudgetExceeded("bits"))?,
            den.checked_neg().ok_or(CertError::BudgetExceeded("bits"))?,
        )
    } else {
        (num, den)
    };
    let g = n.unsigned_abs().gcd(d.unsigned_abs());
    let g_i64 = i64::try_from(g).unwrap_or(1);
    Q::from_pair(n / g_i64, d / g_i64, bits)
}

pub(super) fn poly_bits_ok(p: &[Q]) -> bool {
    poly_deg(p) <= MAX_LOG_DEG && p.iter().all(|c| c.width() <= MAX_EXP_BITS)
}

pub(in crate::real::expression) fn push_guard(
    guards: &mut Vec<P>,
    p: &[Q],
    m: &mut Meter<'_>,
) -> Result<bool> {
    if p.is_empty() {
        return Ok(false);
    }
    if p.len() == 1 {
        return Ok(true);
    }
    let sf = m.square_free(p)?;
    let mon = monic(&sf, m)?;
    if !poly_bits_ok(&mon) {
        return Err(CertError::UnsupportedOperator);
    }
    if !guards.contains(&mon) {
        if guards.len() >= MAX_LOG_GUARDS {
            return Err(CertError::UnsupportedOperator);
        }
        m.coefficients(mon.len())?;
        guards.push(mon);
    }
    Ok(true)
}

/// Evaluates `P((p * t + k) / q)` in `Q[t]`.
pub(in crate::real::expression) fn subst_affine(
    poly: &[Q],
    p: i64,
    k: i64,
    q: u32,
    m: &mut Meter<'_>,
) -> Result<Option<P>> {
    if poly.len() <= 1 {
        return Ok(Some(poly.to_vec()));
    }
    if poly_deg(poly) > MAX_LOG_DEG || p == 0 || q == 0 {
        return Ok(None);
    }
    let bits = m.bits();
    let lin = vec![
        reduced_rat(k, i64::from(q), bits)?,
        reduced_rat(p, i64::from(q), bits)?,
    ];
    let mut acc: P = vec![];
    for c in poly.iter().rev() {
        let prod = m.product(&acc, &lin)?;
        acc = m.combine(&prod, &constant(c.clone()), false)?;
        if !poly_bits_ok(&acc) {
            return Ok(None);
        }
    }
    Ok(Some(acc))
}

/// Checked rational power `r^|p|` enforcing `MAX_EXP_BITS`.
pub(super) fn base_pow_checked(r: &Q, exp: i64, m: &mut Meter<'_>) -> Result<Option<Q>> {
    rat_pow_checked(r, exp, m)
}
