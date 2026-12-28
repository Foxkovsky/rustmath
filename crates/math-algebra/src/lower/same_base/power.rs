//! Fractional power lifting for monomial `SameBase` branches.
use super::super::{Budget, Error, Fraction, Poly, Q, Result};
use super::{Branch, MAX_DEGREE, MAX_INDEX, SameBase, stretch_poly};
use crate::Binary;
use malachite::base::num::arithmetic::traits::Gcd;

fn poly_monic_root(p: &Poly, m: usize, b: &mut Budget) -> Result<Option<Poly>> {
    let deg = p.degree().unwrap_or(0);
    if m < 2 || deg == 0 || !deg.is_multiple_of(m) {
        return Ok(None);
    }
    let d = deg / m;
    let cs = p.coefficients();
    let mut rev = Vec::with_capacity(d + 1);
    b.reserve((d + 1).saturating_mul(size_of::<Q>()))?;
    rev.push(Q::one());
    for k in 1..=d {
        let mut acc = Q::zero();
        for i in 1..=k {
            b.work(1)?;
            let w = (m as i64 + 1) * (i as i64) - (m as i64) * (k as i64);
            if w != 0 {
                let term = Q::from(w).mul(&cs[deg - i], b)?.mul(&rev[k - i], b)?;
                acc = acc.add(&term, b)?;
            }
        }
        let denom = Q::from((m * k) as i64);
        rev.push(acc.div(&denom, b)?);
    }
    if rev[d].is_zero() != cs[0].is_zero() {
        return Ok(None);
    }
    let u = Poly::from_coefficients(rev.into_iter().rev().collect());
    Ok((u.pow(m as u64, b)? == *p).then_some(u))
}

/// Extracts maximal `m >= 2` dividing `index` such that `f = sign * H_0^m`,
/// preserving all original domain guards of `f` on `H_0`.
pub(super) fn extract_base_root(
    f: &Fraction,
    index: u32,
    b: &mut Budget,
) -> Result<Option<(Fraction, u32, i8)>> {
    let (num, den) = (f.numerator(), f.denominator());
    let (da, db) = (num.degree().unwrap_or(0), den.degree().unwrap_or(0));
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
    let Some(lc) = num.leading() else {
        return Ok(None);
    };
    let sign: i8 = if lc.sign().is_lt() { -1 } else { 1 };
    let monic_num = num.monic(b)?;
    for m in (2..=g).rev() {
        let reduced = (index as usize) / m;
        if !g.is_multiple_of(m) || !(2..=MAX_INDEX as usize).contains(&reduced) {
            continue;
        }
        let Ok(m_u32) = u32::try_from(m) else {
            continue;
        };
        let Some(r_lc) = lc.abs().exact_root(m as u64, b)? else {
            continue;
        };
        let u = if da == 0 {
            Poly::one()
        } else {
            let Some(root) = poly_monic_root(&monic_num, m, b)? else {
                continue;
            };
            root
        };
        let v = if db == 0 {
            Poly::one()
        } else {
            let Some(root) = poly_monic_root(den, m, b)? else {
                continue;
            };
            root
        };
        let mut base = Fraction::polynomial(u.scale(&r_lc, b)?).combine(
            Binary::Divide,
            &Fraction::polynomial(v),
            b,
        )?;
        base.require(f, b)?;
        return Ok(Some((base, m_u32, sign)));
    }
    Ok(None)
}

struct FracTerm {
    coeff: Q,
    exp: i64,
    k_need: u32,
    guards: Vec<Poly>,
}

fn parse_frac_branch(
    slot: &Option<Branch>,
    index: u32,
    p: i64,
    q: u32,
    new_k: &mut u32,
    b: &mut Budget,
) -> Result<Option<Option<FracTerm>>> {
    let Some(br) = slot else {
        return Ok(Some(None));
    };
    let Some((c, m)) = br.as_monomial() else {
        return Ok(None);
    };
    if index == 0 || q == 0 || c.is_zero() {
        return Ok(None);
    }
    if c.sign().is_lt() && q.is_multiple_of(2) {
        return Ok(Some(None));
    }
    let Some(num_exp) = i64::from(m).unsigned_abs().checked_mul(p.unsigned_abs()) else {
        return Ok(None);
    };
    let Some(den_exp) = u64::from(index).checked_mul(u64::from(q)) else {
        return Ok(None);
    };
    let g = num_exp.gcd(den_exp);
    let k_need_u64 = den_exp / g;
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
    let Ok(e) = i64::try_from(num_exp / g) else {
        return Ok(None);
    };
    let Some(root) = c.abs().exact_root(u64::from(q), b)? else {
        return Ok(None);
    };
    let mut coeff = root.pow(p, b)?;
    if c.sign().is_lt() && p % 2 != 0 {
        coeff = coeff.neg();
    }
    *new_k = next_k;
    let exp = if (m < 0) ^ (p < 0) { -e } else { e };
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
    b: &mut Budget,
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
    let mut br = match Branch::monomial(t.coeff, exp, b) {
        Ok(v) => v,
        Err(Error::Unsupported(_)) => return Ok(None),
        Err(e) => return Err(e),
    };
    let gf = (new_k / old_k) as usize;
    for g in t.guards {
        if g.degree().unwrap_or(0).saturating_mul(gf) > MAX_DEGREE {
            return Ok(None);
        }
        br.guards.push(stretch_poly(&g, gf, b)?);
    }
    Ok(Some(Some(br)))
}

fn frac_zero(zero: Option<Q>, p: i64, q: u32, b: &mut Budget) -> Result<Option<Option<Q>>> {
    match zero {
        Some(z) if z.is_zero() => Ok(Some((p > 0).then(Q::zero))),
        Some(z) if z.sign().is_lt() && q.is_multiple_of(2) => Ok(Some(None)),
        Some(z) => match z.abs().exact_root(u64::from(q), b)? {
            Some(r) => {
                let v = r.pow(p, b)?;
                Ok(Some(Some(if z.sign().is_lt() && p % 2 != 0 {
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
    pub(super) fn frac_power(self, p: i64, q: u32, b: &mut Budget) -> Result<Option<Self>> {
        let mut new_k = self.index;
        let p0 = parse_frac_branch(&self.pos, self.index, p, q, &mut new_k, b)?;
        let p1 = parse_frac_branch(&self.neg, self.index, p, q, &mut new_k, b)?;
        let (Some(e0), Some(e1)) = (p0, p1) else {
            return Ok(None);
        };
        let (Some(pos), Some(neg)) = (
            build_frac_branch(e0, self.index, new_k, b)?,
            build_frac_branch(e1, self.index, new_k, b)?,
        ) else {
            return Ok(None);
        };
        let Some(zero) = frac_zero(self.zero, p, q, b)? else {
            return Ok(None);
        };
        Ok(Some(Self {
            base: self.base,
            index: new_k,
            pos,
            neg,
            zero,
        }))
    }
}
