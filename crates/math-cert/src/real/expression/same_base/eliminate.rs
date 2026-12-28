//! Prime-factor resultant elimination `Res_u(p(u), u^k - y)` and homogeneous substitution.
use super::super::super::arithmetic::{P, constant};
use super::super::{Meter, Q, Result};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) fn strip_zero_roots(p: &[Q]) -> P {
    let shift = p.iter().take_while(|c| c.is_zero()).count();
    p[shift..].to_vec()
}

fn split_stride(p: &[Q], stride: usize) -> Vec<P> {
    let mut buckets = vec![Vec::new(); stride];
    for (i, c) in p.iter().enumerate() {
        buckets[i % stride].push(c.clone());
    }
    buckets.into_iter().map(poly_q::trim_zeros).collect()
}

fn shift_poly(p: &[Q], shift: usize) -> P {
    if p.is_empty() || shift == 0 {
        return p.to_vec();
    }
    let mut out = vec![Q::zero(); shift];
    out.extend_from_slice(p);
    out
}

fn eliminate_two(p: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let parts = split_stride(p, 2);
    let a0 = m.product(&parts[0], &parts[0])?;
    let a1 = shift_poly(&m.product(&parts[1], &parts[1])?, 1);
    m.combine(&a0, &a1, true)
}

fn eliminate_three(p: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let parts = split_stride(p, 3);
    let t0 = m.power(&parts[0], 3)?;
    let t1 = shift_poly(&m.power(&parts[1], 3)?, 1);
    let t2 = shift_poly(&m.power(&parts[2], 3)?, 2);
    let p01 = m.product(&parts[0], &parts[1])?;
    let p012 = m.product(&p01, &parts[2])?;
    let three = Q::from_pair(3, 1, m.bits())?;
    let cross = shift_poly(&poly_q::poly_scale(&three, &p012, m.bits())?, 1);
    let s = m.combine(&t0, &t1, false)?;
    let s = m.combine(&s, &t2, false)?;
    m.combine(&s, &cross, true)
}

fn pow_mod(base: &[Q], mut exp: u32, modulus: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let mut acc = vec![Q::one()];
    let mut cur = m.divide(base, modulus)?.1;
    while exp > 0 {
        if exp & 1 == 1 {
            let prod = m.product(&acc, &cur)?;
            acc = m.divide(&prod, modulus)?.1;
        }
        exp >>= 1;
        if exp > 0 {
            let sq = m.product(&cur, &cur)?;
            cur = m.divide(&sq, modulus)?.1;
        }
    }
    Ok(acc)
}

fn mat_mul(a: &[Vec<Q>], rhs: &[Vec<Q>], m: &mut Meter<'_>) -> Result<Vec<Vec<Q>>> {
    let d = a.len();
    let bits = m.bits();
    m.pay(d, d.saturating_mul(d).saturating_mul(size_of::<Q>()))?;
    let mut out = vec![vec![Q::zero(); d]; d];
    for i in 0..d {
        for j in 0..d {
            let mut sum = Q::zero();
            for k in 0..d {
                if !a[i][k].is_zero() && !rhs[k][j].is_zero() {
                    let w = a[i][k].width().max(rhs[k][j].width()) as usize;
                    m.pay(1 + w / 64, 0)?;
                    let prod = a[i][k].checked_mul(&rhs[k][j], bits)?;
                    sum = sum.checked_add(&prod, bits)?;
                }
            }
            out[i][j] = sum;
        }
    }
    Ok(out)
}

fn eliminate_prime_fl(p: &[Q], prime: u32, m: &mut Meter<'_>) -> Result<P> {
    let d = p.len().saturating_sub(1);
    if d == 0 {
        return Ok(vec![Q::one()]);
    }
    m.coefficients(d + 1)?;
    m.pay(d, d.saturating_mul(d).saturating_mul(2 * size_of::<Q>()))?;
    let u = vec![Q::zero(), Q::one()];
    let mut r = pow_mod(&u, prime, p, m)?;
    let mut mat = vec![vec![Q::zero(); d]; d];
    for col in 0..d {
        for (row, slot) in mat.iter_mut().enumerate() {
            slot[col] = r.get(row).cloned().unwrap_or_else(Q::zero);
        }
        if col + 1 < d {
            let next = shift_poly(&r, 1);
            r = m.divide(&next, p)?.1;
        }
    }
    let bits = m.bits();
    let mut coeffs = vec![Q::zero(); d + 1];
    coeffs[d] = Q::one();
    let mut cur = vec![vec![Q::zero(); d]; d];
    for (i, row) in cur.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    for step in 1..=d {
        let prod = mat_mul(&mat, &cur, m)?;
        let mut tr = Q::zero();
        for (i, row) in prod.iter().enumerate() {
            tr = tr.checked_add(&row[i], bits)?;
        }
        let step_q = Q::from_pair(step as i64, 1, bits)?;
        let c = tr.neg().checked_div(&step_q, bits)?;
        coeffs[d - step] = c.clone();
        if step < d {
            cur = prod;
            for (i, row) in cur.iter_mut().enumerate() {
                row[i] = row[i].checked_add(&c, bits)?;
            }
        }
    }
    Ok(poly_q::trim_zeros(coeffs))
}

fn compress_gcd(p: &[Q], k: u32) -> (P, u32) {
    let mut g = k;
    for (i, c) in p.iter().enumerate() {
        if !c.is_zero() && i > 0 {
            g = g.gcd(i as u32);
            if g == 1 {
                return (p.to_vec(), k);
            }
        }
    }
    if g <= 1 {
        return (p.to_vec(), k);
    }
    let cs = p.iter().step_by(g as usize).cloned().collect();
    (cs, k / g)
}

fn prime_factors_desc(mut k: u32) -> Vec<u32> {
    let mut factors = Vec::new();
    let mut f = 2u32;
    while f * f <= k {
        while k.is_multiple_of(f) {
            factors.push(f);
            k /= f;
        }
        f = if f == 2 { 3 } else { f + 2 };
    }
    if k > 1 {
        factors.push(k);
    }
    factors.reverse();
    factors
}

pub(super) fn eliminate_power(p: &[Q], k: u32, m: &mut Meter<'_>) -> Result<P> {
    let (compressed, rem_k) = compress_gcd(p, k);
    let mut cur = m.square_free(&compressed)?;
    for prime in prime_factors_desc(rem_k) {
        cur = match prime {
            2 => eliminate_two(&cur, m)?,
            3 => eliminate_three(&cur, m)?,
            other => eliminate_prime_fl(&cur, other, m)?,
        };
        cur = m.square_free(&cur)?;
    }
    Ok(cur)
}

pub(super) fn homogeneous_sub(m_y: &[Q], num: &[Q], den: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let Some((lead, rest)) = m_y.split_last() else {
        return Ok(vec![]);
    };
    let mut acc = constant(lead.clone());
    let mut den_pow = vec![Q::one()];
    for c in rest.iter().rev() {
        den_pow = m.product(&den_pow, den)?;
        acc = m.product(&acc, num)?;
        if !c.is_zero() {
            let term = poly_q::poly_scale(c, &den_pow, m.bits())?;
            acc = m.combine(&acc, &term, false)?;
        }
    }
    Ok(acc)
}
