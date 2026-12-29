//! Independent polynomial arithmetic and positive-root factoring on `(0, +inf)`
//! for `Exp` replay in `math-cert`.
use super::super::super::arithmetic::P;
use super::super::logarithm::primitive;
pub(in crate::real::expression) use super::super::same_base::{monic, poly_deg, unit_monomial};
use super::super::{CertError, Meter, Q, Result, SignDomain, Value};
use super::super::{levels, same_base::Branch};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) const MAX_EXP_DEG: usize = 16;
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

pub(in crate::real::expression) fn strip_zero_roots(p: &[Q]) -> (usize, P) {
    let shift = p.iter().take_while(|c| c.is_zero()).count();
    (shift, p[shift..].to_vec())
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

pub(super) fn gcd_compress(
    num: &[Q],
    den: &[Q],
    guards: &[P],
    m: &mut Meter<'_>,
) -> Result<(u32, P, P, Vec<P>)> {
    let mut g = 0usize;
    for poly in [num, den]
        .into_iter()
        .chain(guards.iter().map(Vec::as_slice))
    {
        for (i, c) in poly.iter().enumerate() {
            if i > 0 && !c.is_zero() {
                g = if g == 0 { i } else { g.gcd(i) };
                if g == 1 {
                    return Ok((1, num.to_vec(), den.to_vec(), guards.to_vec()));
                }
            }
        }
    }
    if g <= 1 {
        return Ok((1, num.to_vec(), den.to_vec(), guards.to_vec()));
    }
    let shrink = |p: &[Q], m: &mut Meter<'_>| -> Result<P> {
        let len = poly_deg(p) / g + 1;
        m.coefficients(len)?;
        let mut cs = vec![Q::zero(); len];
        for (i, c) in p.iter().enumerate() {
            if !c.is_zero() {
                cs[i / g] = c.clone();
            }
        }
        Ok(poly_q::trim_zeros(cs))
    };
    let n = shrink(num, m)?;
    let d = shrink(den, m)?;
    let mut gs = Vec::with_capacity(guards.len());
    for gp in guards {
        gs.push(shrink(gp, m)?);
    }
    Ok((g as u32, n, d, gs))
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
    if k < 0 {
        if num.is_empty() || !push_guard(guards, den, m)? {
            return Ok(false);
        }
        std::mem::swap(num, den);
    }
    let mag = u32::try_from(k.unsigned_abs()).map_err(|_| CertError::UnsupportedOperator)?;
    if poly_deg(num).saturating_mul(mag as usize) > MAX_EXP_DEG
        || poly_deg(den).saturating_mul(mag as usize) > MAX_EXP_DEG
    {
        return Err(CertError::UnsupportedOperator);
    }
    *num = m.power(num, mag)?;
    *den = m.power(den, mag)?;
    Ok(true)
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
            if d != 1 || n.unsigned_abs() > 128 {
                return Ok(None);
            }
            m.pay(n.unsigned_abs() as usize, 0)?;
            let Some(z) = rat_pow_checked(r, n, m)? else {
                return Ok(None);
            };
            levels::rational_order(p, &z, m)
        },
        |level, m| levels::compare_exponent(ratio_exp, level, line, m),
    )
}
