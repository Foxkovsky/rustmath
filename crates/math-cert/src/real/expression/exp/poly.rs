//! Independent polynomial arithmetic and positive-root checks on `(0, +inf)`
//! for `Exp` replay in `math-cert`.
use super::super::super::arithmetic::P;
use super::super::logarithm::primitive;
pub(in crate::real::expression) use super::super::same_base::{poly_deg, unit_monomial};
use super::super::{CertError, Meter, Q, Result, SignDomain, Value};
use super::super::{fraction::Axis, levels, same_base::Branch};
use super::alg::alg_scale;
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) use super::super::fraction::MAX_DEGREE as MAX_EXP_DEG;
pub(super) const MAX_ALIGN_SCALE: u32 = 16;
pub(super) const MAX_SHIFT: i64 = 32;
pub(in crate::real::expression) const MAX_EXP_BITS: u64 = 256;

pub(super) fn parse_affine_align(alpha: &Q, beta: &Q) -> Option<(i64, u32, i64)> {
    let (beta_int, beta_den) = beta.exponent().ok()?;
    let (u, v) = alpha.exponent().ok()?;
    (beta_den == 1 && v <= MAX_ALIGN_SCALE && u.unsigned_abs() <= u64::from(MAX_ALIGN_SCALE))
        .then_some((u, v, beta_int))
}

pub(in crate::real::expression) fn primitive_base(
    q: &Q,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, i64)>> {
    if q.sign_i8() <= 0 || *q == Q::one() {
        return Ok(None);
    }
    Ok(Some(primitive(q, m)?))
}

pub(in crate::real::expression) fn exact_log_int(
    q: &Q,
    r: &Q,
    m: &mut Meter<'_>,
) -> Result<Option<i64>> {
    if q.sign_i8() <= 0 {
        return Ok(None);
    }
    if *q == Q::one() {
        return Ok(Some(0));
    }
    let (p, k) = primitive(q, m)?;
    Ok((p == *r).then_some(k))
}

pub(in crate::real::expression) fn rat_pow_checked(
    q: &Q,
    exp: i64,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    if exp == 0 || *q == Q::one() {
        return Ok(Some(Q::one()));
    }
    if q.abs() == Q::one() {
        return Ok(Some(if exp % 2 == 0 { Q::one() } else { q.clone() }));
    }
    if q.is_zero() {
        return Ok((exp > 0).then(Q::zero));
    }
    let mag = exp.unsigned_abs();
    let Ok(mag32) = u32::try_from(mag) else {
        return Ok(None);
    };
    let est = q.width().saturating_mul(mag);
    if est > MAX_EXP_BITS.saturating_mul(2) {
        return Ok(None);
    }
    let bits = m.bits().min(MAX_EXP_BITS);
    let base = if exp < 0 {
        Q::one().checked_div(q, bits)?
    } else {
        q.clone()
    };
    let Ok(val) = base.checked_pow(mag32, bits) else {
        return Ok(None);
    };
    Ok((val.width() <= MAX_EXP_BITS).then_some(val))
}

pub(super) fn subst_monomial(
    p: &[Q],
    c: &Q,
    u: i32,
    m: &mut Meter<'_>,
) -> Result<Option<(P, i32)>> {
    if p.is_empty() {
        return Ok(Some((vec![], 0)));
    }
    let d = poly_deg(p);
    let step = usize::try_from(u.unsigned_abs()).unwrap_or(usize::MAX);
    let out_deg = d.saturating_mul(step);
    if out_deg > MAX_EXP_DEG {
        return Ok(None);
    }
    let len = out_deg + 1;
    m.coefficients(len)?;
    let bits = m.bits().min(MAX_EXP_BITS);
    let mut cs = vec![Q::zero(); len];
    let mut c_pow = Q::one();
    for (i, coeff) in p.iter().enumerate() {
        if !coeff.is_zero() {
            let Ok(val) = coeff.checked_mul(&c_pow, bits) else {
                return Ok(None);
            };
            let idx = if u >= 0 { i * step } else { (d - i) * step };
            cs[idx] = val;
        }
        if i < d {
            let Ok(next) = c_pow.checked_mul(c, bits) else {
                return Ok(None);
            };
            c_pow = next;
        }
    }
    let shift = if u >= 0 { 0 } else { -(out_deg as i32) };
    Ok(Some((poly_q::trim_zeros(cs), shift)))
}

/// The numerator, denominator and guards use the same positive coordinate. A
/// substitution t -> t^g is allowed only if it preserves every guard.
pub(super) fn normalize_power(
    num: &mut P,
    den: &mut P,
    guards: &mut Vec<P>,
    exp: &mut Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if !Axis::Positive.normalize(num, den, guards, m)? {
        return Ok(false);
    }
    if num.is_empty() {
        return Ok(true);
    }
    let mut g = 0usize;
    for p in [&*num, &*den].into_iter().chain(guards.iter()) {
        m.pay(p.len(), 0)?;
        for (i, c) in p.iter().enumerate().skip(1) {
            if !c.is_zero() {
                g = g.gcd(i);
            }
        }
    }
    if g > 1 {
        for p in [&mut *num, &mut *den].into_iter().chain(guards.iter_mut()) {
            let mut i = 0_usize;
            p.retain(|_| {
                let keep = i.is_multiple_of(g);
                i += 1;
                keep
            });
        }
        let k = i64::try_from(g).map_err(|_| CertError::UnsupportedOperator)?;
        *exp = alg_scale(exp, &Q::from_pair(k, 1, m.bits())?, line, m)?;
    }
    if !poly_bits_ok(num) || !poly_bits_ok(den) {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(true)
}

pub(super) fn push_guard(guards: &mut Vec<P>, p: &[Q], m: &mut Meter<'_>) -> Result<bool> {
    Branch::push_guard(guards, p, m)
}

pub(super) fn poly_bits_ok(p: &[Q]) -> bool {
    poly_deg(p) <= MAX_EXP_DEG && p.iter().all(|c| c.width() <= MAX_EXP_BITS)
}

pub(super) fn rat_poly_int_power(
    num: &mut P,
    den: &mut P,
    guards: &mut Vec<P>,
    k: i64,
    m: &mut Meter<'_>,
) -> Result<bool> {
    Axis::Positive.power(num, den, guards, k, MAX_EXP_DEG, m)
}

pub(in crate::real::expression) fn eval_exp_poly(
    p: &[Q],
    r: &Q,
    ratio_exp: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    if *r <= Q::one() {
        return Err(CertError::UnsupportedOperator);
    }
    levels::signs(
        levels::count(p, true, m)?,
        p.last().map_or(0, Q::sign_i8),
        line,
        m,
        |level, m| {
            let (n, d) = level.exponent()?;
            if d > 2 {
                return Ok(None);
            }
            let k = n.div_euclid(i64::from(d));
            let Some((order, left)) = at_power(p, r, k, m)? else {
                return Ok(None);
            };
            if d == 1 {
                return Ok(Some(order));
            }
            // Half-integers label disjoint open gaps between consecutive
            // powers. A sign change gives at least one root. The global
            // distinct-root count then forces exactly one, of odd order.
            let Some((mult, right)) = at_power(p, r, k + 1, m)? else {
                return Ok(None);
            };
            let before = if mult.is_multiple_of(2) {
                right
            } else {
                -right
            };
            Ok((left != before).then_some(1))
        },
        |level, m| {
            let (n, d) = level.exponent()?;
            if d == 1 {
                return levels::compare_exponent(ratio_exp, level, line, m);
            }
            let k = n.div_euclid(2);
            let low = Q::from_pair(k, 1, m.bits())?;
            let high = Q::from_pair(k + 1, 1, m.bits())?;
            let mut signs = levels::compare_exponent(ratio_exp, &low, line, m)?;
            let upper = levels::compare_exponent(ratio_exp, &high, line, m)?;
            if signs.len() != upper.len() {
                return Err(CertError::CompletenessUnproved);
            }
            for (slot, hi) in signs.iter_mut().zip(upper) {
                *slot = match (*slot, hi) {
                    (None, None) => None,
                    (Some(-1 | 0), Some(-1)) => Some(-1),
                    (Some(1), Some(0 | 1)) => Some(1),
                    _ => return Err(CertError::TranscendentalSignUnproved),
                };
            }
            Ok(signs)
        },
    )
}

fn at_power(p: &[Q], r: &Q, k: i64, m: &mut Meter<'_>) -> Result<Option<(usize, i8)>> {
    if k.unsigned_abs() > 128 {
        return Ok(None);
    }
    m.pay(k.unsigned_abs() as usize, 0)?;
    let Some(z) = rat_pow_checked(r, k, m)? else {
        return Ok(None);
    };
    levels::local_sign(p, &z, m).map(Some)
}
