//! Independent polynomial arithmetic and positive-root factoring on `(0, +inf)`
//! for `Exp` replay in `math-cert`.
use super::super::super::arithmetic::P;
use super::super::logarithm::primitive;
use super::super::same_base::{Branch, cauchy_bound, has_positive_roots};
pub(in crate::real::expression) use super::super::same_base::{monic, poly_deg, unit_monomial};
use super::super::{CertError, Meter, Q, Result, SignDomain, Value};
use super::alg::const_alg;
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) const MAX_EXP_DEG: usize = 16;
pub(super) const MAX_ALIGN_SCALE: u32 = 16;
pub(super) const MAX_SHIFT: i64 = 32;
pub(in crate::real::expression) const MAX_EXP_BITS: u64 = 256;
pub(super) const MAX_POWER_ROOT_STEPS: usize = 128;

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

pub(in crate::real::expression) fn inv_cauchy_bound(p: &[Q], m: &mut Meter<'_>) -> Result<Q> {
    let c0 = p
        .first()
        .filter(|c| !c.is_zero())
        .ok_or(CertError::NonCanonicalWitness)?
        .abs();
    let bits = m.bits();
    let mut max_r = Q::zero();
    for c in &p[1..] {
        let ratio = c.abs().checked_div(&c0, bits)?;
        if ratio > max_r {
            max_r = ratio;
        }
    }
    Q::one().checked_div(&max_r.checked_add(&Q::one(), bits)?, bits)
}

pub(in crate::real::expression) fn divide_root(
    mut p: P,
    root: &Q,
    m: &mut Meter<'_>,
) -> Result<(P, usize)> {
    let lin = vec![root.neg(), Q::one()];
    let mut mult = 0usize;
    while p.len() > 1 && m.eval(&p, root)? == 0 {
        let (q, r) = m.divide(&p, &lin)?;
        if !r.is_empty() {
            return Err(CertError::NonCanonicalWitness);
        }
        p = q;
        mult += 1;
    }
    Ok((p, mult))
}

pub(super) type ExpFactor = (Vec<((i64, i64), usize)>, i8);

fn scan_power_roots(
    rem: &mut P,
    step_base: &Q,
    dir: i64,
    bound: &Q,
    bit_limit: u64,
    roots: &mut Vec<(i64, usize)>,
    m: &mut Meter<'_>,
) -> Result<()> {
    let bits = m.bits();
    let mut pow = step_base.clone();
    let mut k = dir;
    let mut steps = 0usize;
    while rem.len() > 1 && pow.width() <= bit_limit && steps < MAX_POWER_ROOT_STEPS {
        steps += 1;
        let in_range = if dir > 0 {
            pow <= *bound
        } else {
            pow >= *bound
        };
        if !in_range {
            break;
        }
        m.pay(1, 0)?;
        let (next, mult) = divide_root(std::mem::take(rem), &pow, m)?;
        *rem = next;
        if mult > 0 {
            roots.push((k, mult));
        }
        let Ok(next_pow) = pow.checked_mul(step_base, bits) else {
            break;
        };
        pow = next_pow;
        k += dir;
    }
    Ok(())
}

fn poly_bit_limit(p: &[Q]) -> u64 {
    p.iter()
        .map(Q::width)
        .max()
        .unwrap_or(0)
        .saturating_mul(2)
        .saturating_add(16)
        .min(MAX_EXP_BITS)
}

fn slice_gcd(rem: &[Q], q: usize, m: &mut Meter<'_>) -> Result<Option<P>> {
    let mut acc: Option<P> = None;
    for j in 0..q {
        let cap = rem.len() / q + 1;
        m.coefficients(cap)?;
        let mut slice = Vec::with_capacity(cap);
        let mut k = j;
        while k < rem.len() {
            slice.push(rem[k].clone());
            k += q;
        }
        let p = poly_q::trim_zeros(slice);
        if p.is_empty() {
            continue;
        }
        acc = Some(match acc {
            None => p,
            Some(prev) => m.gcd(prev, p)?,
        });
        if acc.as_ref().is_some_and(|g| g.len() <= 1) {
            return Ok(None);
        }
    }
    Ok(acc.filter(|g| g.len() > 1))
}

fn divide_binomial(rem: &mut P, q: usize, c: &Q, m: &mut Meter<'_>) -> Result<usize> {
    m.coefficients(q + 1)?;
    let mut binom = vec![Q::zero(); q + 1];
    binom[0] = c.neg();
    binom[q] = Q::one();
    let mut mult = 0usize;
    while poly_deg(rem) >= q && rem.len() > 1 {
        let (quo, r_poly) = m.divide(rem, &binom)?;
        if !r_poly.is_empty() {
            break;
        }
        *rem = quo;
        mult += 1;
    }
    Ok(mult)
}

fn extract_fractional_power_roots(
    rem: &mut P,
    r: &Q,
    roots: &mut Vec<((i64, i64), usize)>,
    m: &mut Meter<'_>,
) -> Result<()> {
    let r_inv = Q::one().checked_div(r, m.bits())?;
    let mut q = 2usize;
    while rem.len() > 1 && poly_deg(rem) >= q {
        if let Some(g) = slice_gcd(rem, q, m)? {
            let (_, mut g_red) = strip_zero_roots(&g);
            if g_red.len() > 1 {
                let g_bits = poly_bit_limit(&g_red);
                let mut cand = Vec::new();
                let upper = cauchy_bound(&g_red, m)?;
                scan_power_roots(&mut g_red, r, 1, &upper, g_bits, &mut cand, m)?;
                if g_red.len() > 1 {
                    let lower = inv_cauchy_bound(&g_red, m)?;
                    scan_power_roots(&mut g_red, &r_inv, -1, &lower, g_bits, &mut cand, m)?;
                }
                for (p, _) in cand {
                    if p.unsigned_abs().gcd(q as u64) != 1 {
                        continue;
                    }
                    let Some(c) = rat_pow_checked(r, p, m)? else {
                        continue;
                    };
                    let mult = divide_binomial(rem, q, &c, m)?;
                    if mult > 0 {
                        roots.push(((p, q as i64), mult));
                    }
                }
            }
        }
        q += 1;
    }
    Ok(())
}

/// Factors nonzero `p(t)` over primitive `r > 1`: extracts all rational-power
/// roots `t = r^(p/q)` (`q >= 1`, `gcd(|p|, q) = 1`) and verifies via Sturm
/// (`has_positive_roots`) that the cofactor has zero roots on `(0, +inf)`.
pub(super) fn factor_exp_poly(p: &[Q], r: &Q, m: &mut Meter<'_>) -> Result<Option<ExpFactor>> {
    if p.is_empty() || *r <= Q::one() {
        return Ok(None);
    }
    let (_, mut rem) = strip_zero_roots(p);
    if rem.len() <= 1 {
        let s = rem.first().map_or(0, Q::sign_i8);
        return Ok(Some((Vec::new(), s)));
    }
    let bit_limit = poly_bit_limit(&rem);
    let mut int_roots = Vec::new();
    let (next, m0) = divide_root(rem, &Q::one(), m)?;
    rem = next;
    if m0 > 0 {
        int_roots.push((0, m0));
    }
    if rem.len() > 1 {
        let upper = cauchy_bound(&rem, m)?;
        scan_power_roots(&mut rem, r, 1, &upper, bit_limit, &mut int_roots, m)?;
    }
    if rem.len() > 1 {
        let lower = inv_cauchy_bound(&rem, m)?;
        let r_inv = Q::one().checked_div(r, m.bits())?;
        scan_power_roots(&mut rem, &r_inv, -1, &lower, bit_limit, &mut int_roots, m)?;
    }
    let mut roots: Vec<((i64, i64), usize)> = int_roots
        .into_iter()
        .map(|(k, mult)| ((k, 1), mult))
        .collect();
    if rem.len() > 2 {
        extract_fractional_power_roots(&mut rem, r, &mut roots, m)?;
    }
    if rem.len() > 1 && has_positive_roots(&rem, m)? {
        return Ok(None);
    }
    let rem_sign = m.eval(&rem, &Q::one())?;
    Ok(Some((roots, rem_sign)))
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
    let Some((roots, rem_sign)) = factor_exp_poly(p, r, m)? else {
        return Err(CertError::UnsupportedOperator);
    };
    let mut out = vec![Some(rem_sign); line.len()];
    let bits = m.bits();
    for ((root_p, root_q), mult) in roots {
        let target = const_alg(Q::from_pair(root_p, root_q, bits)?, line);
        let cmp = ratio_exp.compare(&target, line, m)?;
        let even = mult.is_multiple_of(2);
        for (slot, c) in out.iter_mut().zip(cmp) {
            *slot = if c.left && c.right {
                slot.map(|acc| {
                    let f = if even {
                        c.difference.abs()
                    } else {
                        c.difference
                    };
                    acc * f
                })
            } else {
                None
            };
        }
    }
    Ok(out)
}
