//! Fractional power lifting for monomial `SameBase` branches in `math-cert`.
use super::super::super::arithmetic::P;
use super::super::{Meter, Q, Result};
use super::branch::{Branch, poly_deg, stretch_poly};
use super::{MAX_DEGREE, MAX_INDEX, SameBase, rat_pow_signed};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

#[derive(Clone, Copy)]
pub(super) enum BaseRelation {
    Direct,
    Reciprocal,
}

fn poly_pow_small(p: &[Q], k: usize, m: &mut Meter<'_>) -> Result<P> {
    if k == 1 {
        Ok(p.to_vec())
    } else {
        m.power(p, k as u32)
    }
}

pub(super) fn match_base(
    a1: &[Q],
    b1: &[Q],
    a2: &[Q],
    b2: &[Q],
    m: &mut Meter<'_>,
) -> Result<Option<(Q, BaseRelation, u32)>> {
    let (Some(l1), Some(l2)) = (a1.last(), a2.last()) else {
        return Ok(None);
    };
    let bits = m.bits();
    if a1.len() <= 1 && b1.len() <= 1 {
        return (a2.len() <= 1 && b2.len() <= 1)
            .then(|| Ok((l2.checked_div(l1, bits)?, BaseRelation::Direct, 1)))
            .transpose();
    }
    let (da1, db1) = (poly_deg(a1), poly_deg(b1));
    let (da2, db2) = (poly_deg(a2), poly_deg(b2));
    let m_dir = da2
        .checked_div(da1)
        .or_else(|| db2.checked_div(db1))
        .unwrap_or(0);
    if (1..=MAX_DEGREE).contains(&m_dir)
        && da2 == m_dir * da1
        && db2 == m_dir * db1
        && b2 == poly_pow_small(b1, m_dir, m)?.as_slice()
    {
        let c = l2.checked_div(&l1.checked_pow(m_dir as u32, bits)?, bits)?;
        if poly_q::poly_scale(&c, &poly_pow_small(a1, m_dir, m)?, bits)? == a2 {
            return Ok(Some((c, BaseRelation::Direct, m_dir as u32)));
        }
    }
    let m_rec = db2
        .checked_div(da1)
        .or_else(|| da2.checked_div(db1))
        .unwrap_or(0);
    if (1..=MAX_DEGREE).contains(&m_rec) && db2 == m_rec * da1 && da2 == m_rec * db1 {
        let l1_m = l1.checked_pow(m_rec as u32, bits)?;
        if poly_q::poly_scale(&l1_m, b2, bits)? == poly_pow_small(a1, m_rec, m)?
            && poly_q::poly_scale(l2, &poly_pow_small(b1, m_rec, m)?, bits)? == a2
        {
            return Ok(Some((
                l1_m.checked_mul(l2, bits)?,
                BaseRelation::Reciprocal,
                m_rec as u32,
            )));
        }
    }
    Ok(None)
}

fn poly_monic_root(p: &[Q], k_pow: usize, m: &mut Meter<'_>) -> Result<Option<P>> {
    let deg = poly_deg(p);
    if k_pow < 2 || deg == 0 || !deg.is_multiple_of(k_pow) {
        return Ok(None);
    }
    let d = deg / k_pow;
    let bits = m.bits();
    m.coefficients(d + 1)?;
    let mut rev = Vec::with_capacity(d + 1);
    rev.push(Q::one());
    for k in 1..=d {
        let mut acc = Q::zero();
        for i in 1..=k {
            m.pay(1, 0)?;
            let w = (k_pow as i64 + 1) * (i as i64) - (k_pow as i64) * (k as i64);
            if w != 0 {
                let qw = Q::from_pair(w, 1, bits)?;
                let term = qw
                    .checked_mul(&p[deg - i], bits)?
                    .checked_mul(&rev[k - i], bits)?;
                acc = acc.checked_add(&term, bits)?;
            }
        }
        let denom = Q::from_pair((k_pow * k) as i64, 1, bits)?;
        rev.push(acc.checked_div(&denom, bits)?);
    }
    if rev[d].is_zero() != p[0].is_zero() {
        return Ok(None);
    }
    let Ok(k_u32) = u32::try_from(k_pow) else {
        return Ok(None);
    };
    let u: P = rev.into_iter().rev().collect();
    Ok((m.power(&u, k_u32)? == p).then_some(u))
}

/// Extracts maximal `k >= 2` dividing `index` such that `num/den = sign * (u/v)^k`.
pub(super) fn extract_base_root(
    num: &[Q],
    den: &[Q],
    index: u32,
    m: &mut Meter<'_>,
) -> Result<Option<(P, P, u32, i8)>> {
    let (da, db) = (poly_deg(num), poly_deg(den));
    if da == 0 && db == 0 {
        return Ok(None);
    }
    let deg_g = match (da, db) {
        (0, y) => y,
        (x, 0) => x,
        (x, y) => x.gcd(y),
    };
    let g = deg_g.gcd(index as usize);
    if g < 2 {
        return Ok(None);
    }
    let Some(lc) = num.last() else {
        return Ok(None);
    };
    let sign = lc.sign_i8();
    let bits = m.bits();
    let inv_lc = Q::one().checked_div(lc, bits)?;
    let monic_num = poly_q::poly_scale(&inv_lc, num, bits)?;
    for k in (2..=g).rev() {
        let reduced = (index as usize) / k;
        if !g.is_multiple_of(k) || !(2..=MAX_INDEX as usize).contains(&reduced) {
            continue;
        }
        let Ok(k_u32) = u32::try_from(k) else {
            continue;
        };
        let w = usize::try_from(lc.width()).unwrap_or(usize::MAX);
        m.pay(1 + w / 32, w.saturating_mul(2))?;
        let Some(r_lc) = lc.root_magnitude(k_u32) else {
            continue;
        };
        let u = if da == 0 {
            vec![Q::one()]
        } else {
            let Some(root) = poly_monic_root(&monic_num, k, m)? else {
                continue;
            };
            root
        };
        let v = if db == 0 {
            vec![Q::one()]
        } else {
            let Some(root) = poly_monic_root(den, k, m)? else {
                continue;
            };
            root
        };
        return Ok(Some((poly_q::poly_scale(&r_lc, &u, bits)?, v, k_u32, sign)));
    }
    Ok(None)
}

struct FracTerm {
    coeff: Q,
    exp: i64,
    k_need: u32,
    guards: Vec<P>,
}

fn parse_frac_branch(
    slot: &Option<Branch>,
    index: u32,
    p: i64,
    q: u32,
    new_k: &mut u32,
    m: &mut Meter<'_>,
) -> Result<Option<Option<FracTerm>>> {
    let Some(br) = slot else {
        return Ok(Some(None));
    };
    let Some((c, exp_m)) = br.as_monomial() else {
        return Ok(None);
    };
    if index == 0 || q == 0 || c.is_zero() {
        return Ok(None);
    }
    if c.sign_i8() < 0 && q.is_multiple_of(2) {
        return Ok(Some(None));
    }
    let Some(num_e) = i64::from(exp_m)
        .unsigned_abs()
        .checked_mul(p.unsigned_abs())
    else {
        return Ok(None);
    };
    let Some(den_e) = u64::from(index).checked_mul(u64::from(q)) else {
        return Ok(None);
    };
    let g = num_e.gcd(den_e);
    let k_need_u64 = den_e / g;
    if k_need_u64 > u64::from(MAX_INDEX) {
        return Ok(None);
    }
    let g2 = u64::from(*new_k).gcd(k_need_u64);
    let Some(next_k_u64) = (u64::from(*new_k) / g2).checked_mul(k_need_u64) else {
        return Ok(None);
    };
    if next_k_u64 > u64::from(MAX_INDEX) {
        return Ok(None);
    }
    let k_need = k_need_u64 as u32;
    let next_k = next_k_u64 as u32;
    let Ok(e) = i64::try_from(num_e / g) else {
        return Ok(None);
    };
    let w = usize::try_from(c.width()).unwrap_or(usize::MAX);
    m.pay(1 + w / 32, w.saturating_mul(2))?;
    let Some(root) = c.root_magnitude(q) else {
        return Ok(None);
    };
    let mut coeff = rat_pow_signed(&root, p, m)?;
    if c.sign_i8() < 0 && p % 2 != 0 {
        coeff = coeff.neg();
    }
    *new_k = next_k;
    let exp = if (exp_m < 0) ^ (p < 0) { -e } else { e };
    Ok(Some(Some(FracTerm {
        coeff,
        exp,
        k_need,
        guards: br.guards.clone(),
    })))
}

fn build_frac_branch(
    entry: Option<FracTerm>,
    old_k: u32,
    new_k: u32,
    m: &mut Meter<'_>,
) -> Result<Option<Option<Branch>>> {
    let Some(t) = entry else {
        return Ok(Some(None));
    };
    let Some(exp) = t
        .exp
        .checked_mul(i64::from(new_k / t.k_need))
        .and_then(|v| i32::try_from(v).ok())
    else {
        return Ok(None);
    };
    let Some(mut br) = Branch::monomial(t.coeff, exp, m)? else {
        return Ok(None);
    };
    let gf = (new_k / old_k) as usize;
    for g in t.guards {
        if poly_deg(&g).saturating_mul(gf) > MAX_DEGREE {
            return Ok(None);
        }
        br.guards.push(stretch_poly(&g, gf, m)?);
    }
    Ok(Some(Some(br)))
}

fn frac_zero(zero: Option<Q>, p: i64, q: u32, m: &mut Meter<'_>) -> Result<Option<Option<Q>>> {
    match zero {
        Some(z) if z.is_zero() => Ok(Some((p > 0).then(Q::zero))),
        Some(z) if z.sign_i8() < 0 && q.is_multiple_of(2) => Ok(Some(None)),
        Some(z) => match z.root_magnitude(q) {
            Some(r) => {
                let v = rat_pow_signed(&r, p, m)?;
                Ok(Some(Some(if z.sign_i8() < 0 && p % 2 != 0 {
                    v.neg()
                } else {
                    v
                })))
            }
            None => Ok(None),
        },
        None => Ok(Some(None)),
    }
}

impl SameBase {
    pub(super) fn frac_power(self, p: i64, q: u32, m: &mut Meter<'_>) -> Result<Option<Self>> {
        let mut new_k = self.index;
        let p0 = parse_frac_branch(&self.pos, self.index, p, q, &mut new_k, m)?;
        let p1 = parse_frac_branch(&self.neg, self.index, p, q, &mut new_k, m)?;
        let (Some(e0), Some(e1)) = (p0, p1) else {
            return Ok(None);
        };
        let (Some(pos), Some(neg)) = (
            build_frac_branch(e0, self.index, new_k, m)?,
            build_frac_branch(e1, self.index, new_k, m)?,
        ) else {
            return Ok(None);
        };
        let Some(zero) = frac_zero(self.zero, p, q, m)? else {
            return Ok(None);
        };
        Ok(Some(Self {
            base_num: self.base_num,
            base_den: self.base_den,
            index: new_k,
            pos,
            neg,
            zero,
            valid: self.valid,
        }))
    }
}
