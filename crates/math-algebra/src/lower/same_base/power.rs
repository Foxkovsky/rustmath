//! Fractional power lifting for monomial `SameBase` branches.
use super::super::{Budget, Error, Poly, Q, Result};
use super::{Branch, MAX_DEGREE, MAX_INDEX, SameBase, stretch_poly};
use malachite::base::num::arithmetic::traits::{Gcd, Lcm};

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
    if c.sign().is_lt() && q.is_multiple_of(2) {
        return Ok(Some(None));
    }
    let Some(root) = c.abs().exact_root(u64::from(q), b)? else {
        return Ok(None);
    };
    let num_exp = i64::from(m).unsigned_abs().saturating_mul(p.unsigned_abs());
    let den_exp = u64::from(index).saturating_mul(u64::from(q));
    let g = num_exp.gcd(den_exp);
    let k_need = u32::try_from(den_exp / g).unwrap_or(u32::MAX);
    *new_k = (*new_k).lcm(k_need);
    if *new_k > MAX_INDEX {
        return Ok(None);
    }
    let mut coeff = root.pow(p, b)?;
    if c.sign().is_lt() && p % 2 != 0 {
        coeff = coeff.neg();
    }
    let e = i64::try_from(num_exp / g).unwrap_or(i64::MAX);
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
