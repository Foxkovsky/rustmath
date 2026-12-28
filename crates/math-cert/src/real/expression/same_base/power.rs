//! Fractional power lifting for monomial `SameBase` branches in `math-cert`.
use super::super::super::arithmetic::P;
use super::super::{Meter, Q, Result};
use super::branch::{Branch, poly_deg, stretch_poly};
use super::{MAX_DEGREE, MAX_INDEX, SameBase, rat_pow_signed};
use malachite_base::num::arithmetic::traits::{Gcd, Lcm};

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
    if c.sign_i8() < 0 && q.is_multiple_of(2) {
        return Ok(Some(None));
    }
    let Some(root) = c.root_magnitude(q) else {
        return Ok(None);
    };
    let num_e = i64::from(exp_m)
        .unsigned_abs()
        .saturating_mul(p.unsigned_abs());
    let den_e = u64::from(index).saturating_mul(u64::from(q));
    let g = num_e.gcd(den_e);
    let k_need = u32::try_from(den_e / g).unwrap_or(u32::MAX);
    *new_k = (*new_k).lcm(k_need);
    if *new_k > MAX_INDEX {
        return Ok(None);
    }
    let mut coeff = rat_pow_signed(&root, p, m)?;
    if c.sign_i8() < 0 && p % 2 != 0 {
        coeff = coeff.neg();
    }
    let e = i64::try_from(num_e / g).unwrap_or(i64::MAX);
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
