//! Independent polynomial root factoring, affine substitution, and Sturm
//! cofactor verification for `LogRat` replay in `math-cert`.
use super::super::super::arithmetic::{P, constant, root_count};
use super::super::exp::poly::{
    MAX_EXP_BITS, divide_root, inv_cauchy_bound, poly_deg, rat_pow_checked, strip_zero_roots,
};
use super::super::same_base::monic;
use super::super::{CertError, Meter, Q, Result};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) const MAX_LOG_DEG: usize = 12;
pub(super) const MAX_LOG_ROOT_DEN: u32 = 16;
pub(super) const MAX_LOG_ROOT_NUM: i64 = 32;
pub(super) const MAX_LOG_MERGE_EXP: i64 = 16;
pub(super) const MAX_LOG_ALIGN_EXP: u32 = 8;
pub(super) const MAX_LOG_GUARDS: usize = 32;

pub(super) type LogFactor = (Vec<((i64, u32), usize)>, i8);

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

pub(super) fn push_guard(guards: &mut Vec<P>, p: &[Q], m: &mut Meter<'_>) -> Result<bool> {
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

const MAX_EXACT_LOG_ROOT_NUM: i64 = 256;

fn push_exact_root(roots: &mut Vec<((i64, u32), usize)>, r: &Q, mult: usize) -> bool {
    let Ok((p, q)) = r.exponent() else {
        return false;
    };
    if q == 0 || q > MAX_LOG_ROOT_DEN || p.unsigned_abs() > MAX_EXACT_LOG_ROOT_NUM as u64 {
        return false;
    }
    roots.push(((p, q), mult));
    true
}

fn factor_low_deg(
    rem: &mut P,
    roots: &mut Vec<((i64, u32), usize)>,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let bits = m.bits();
    if rem.len() == 2 {
        let r = rem[0].neg().checked_div(&rem[1], bits)?;
        if !push_exact_root(roots, &r, 1) {
            return Ok(false);
        }
        *rem = vec![rem[1].clone()];
        return Ok(true);
    }
    if rem.len() == 3 {
        let (c, b, a) = (&rem[0], &rem[1], &rem[2]);
        let four_ac = Q::from_pair(4, 1, bits)?
            .checked_mul(a, bits)?
            .checked_mul(c, bits)?;
        let disc = b.checked_mul(b, bits)?.checked_sub(&four_ac, bits)?;
        if disc.sign_i8() < 0 {
            return Ok(true);
        }
        let two_a = a.checked_mul(&Q::from_pair(2, 1, bits)?, bits)?;
        if disc.is_zero() {
            let r = b.neg().checked_div(&two_a, bits)?;
            if !push_exact_root(roots, &r, 2) {
                return Ok(false);
            }
            *rem = vec![a.clone()];
            return Ok(true);
        }
        let Some(s) = disc.root_magnitude(2) else {
            return Ok(false);
        };
        let r1 = b.neg().checked_add(&s, bits)?.checked_div(&two_a, bits)?;
        let r2 = b.neg().checked_sub(&s, bits)?.checked_div(&two_a, bits)?;
        if !push_exact_root(roots, &r1, 1) || !push_exact_root(roots, &r2, 1) {
            return Ok(false);
        }
        *rem = vec![a.clone()];
    }
    Ok(true)
}

fn scan_high_deg_roots(
    rem: &mut P,
    roots: &mut Vec<((i64, u32), usize)>,
    m: &mut Meter<'_>,
) -> Result<()> {
    let upper = super::super::same_base::cauchy_bound(rem, m)?;
    let lower = inv_cauchy_bound(rem, m)?;
    let bits = m.bits();
    for q in 1..=MAX_LOG_ROOT_DEN {
        if rem.len() <= 3 {
            break;
        }
        for p_abs in 1..=MAX_LOG_ROOT_NUM {
            if rem.len() <= 3 {
                break;
            }
            if p_abs.unsigned_abs().gcd(u64::from(q)) != 1 {
                continue;
            }
            let r_pos = Q::from_pair(p_abs, i64::from(q), bits)?;
            if r_pos > upper || r_pos < lower {
                continue;
            }
            m.pay(1, 0)?;
            let (next, mp) = divide_root(std::mem::take(rem), &r_pos, m)?;
            *rem = next;
            if mp > 0 {
                roots.push(((p_abs, q), mp));
            }
            if rem.len() > 3 {
                let r_neg = r_pos.neg();
                let (next, mn) = divide_root(std::mem::take(rem), &r_neg, m)?;
                *rem = next;
                if mn > 0 {
                    roots.push(((-p_abs, q), mn));
                }
            }
        }
    }
    Ok(())
}

/// Factors nonzero `p(t)` over bounded rational roots `p/q` (`1 <= q <= 16`,
/// `|p| <= 32`, or exact linear/quadratic roots with `|p| <= 256`) and certifies
/// via Sturm (`root_count`) on `(-inf, +inf)` that the cofactor has zero real roots.
pub(super) fn factor_log_poly(p: &[Q], m: &mut Meter<'_>) -> Result<Option<LogFactor>> {
    if p.is_empty() {
        return Ok(None);
    }
    let (m0, mut rem) = strip_zero_roots(p);
    let mut roots = Vec::new();
    if m0 > 0 {
        roots.push(((0, 1), m0));
    }
    if rem.len() > 3 {
        scan_high_deg_roots(&mut rem, &mut roots, m)?;
    }
    if !factor_low_deg(&mut rem, &mut roots, m)? {
        return Ok(None);
    }
    if rem.len() > 3 {
        if poly_deg(&rem) % 2 == 1 {
            return Ok(None);
        }
        let sf = m.square_free(&rem)?;
        if root_count(&sf, m)? > 0 {
            return Ok(None);
        }
    }
    let rem_sign = rem.last().map_or(0, Q::sign_i8);
    Ok(Some((roots, rem_sign)))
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
