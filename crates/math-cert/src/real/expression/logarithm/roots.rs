//! Exact Sturm + rational-grid root extraction and cell-wise polynomial sign
//! evaluation for same-base logarithmic rational expressions.
use super::super::super::arithmetic::{P, root_count, tarski};
use super::super::{CertError, Meter, Q, Result, SignDomain, Value};
use super::align::factor_signs;
use super::product::ratio_minus_one;
use malachite_base::num::basic::traits::One;
use malachite_nz::integer::Integer;
use std::cmp::Ordering;

fn cauchy_bound(p: &[Q], m: &mut Meter<'_>) -> Result<Q> {
    let lead = p
        .last()
        .filter(|c| !c.is_zero())
        .ok_or(CertError::NonCanonicalWitness)?
        .abs();
    let bits = m.bits();
    let mut max_r = Q::zero();
    for c in &p[..p.len() - 1] {
        let r = c.abs().checked_div(&lead, bits)?;
        if r.cmp_exact(&max_r) == Ordering::Greater {
            max_r = r;
        }
    }
    max_r.checked_add(&Q::one(), bits)
}

fn grid_search_root(
    sf: &[Q],
    lo: &Q,
    hi: &Q,
    scale: &malachite_nz::natural::Natural,
    m: &mut Meter<'_>,
) -> Result<Q> {
    let (mut k_lo, mut k_hi) = Q::strict_grid_bounds(lo, hi, scale);
    let s_lo = m.eval(sf, lo)?;
    while k_lo <= k_hi {
        m.pay(1, 0)?;
        let k_mid = (&k_lo + &k_hi) >> 1u32;
        let cand = Q::from_grid_point(&k_mid, scale, m.bits())?;
        let sm = m.eval(sf, &cand)?;
        if sm == 0 {
            return Ok(cand);
        }
        if s_lo * sm < 0 {
            k_hi = k_mid - Integer::ONE;
        } else {
            k_lo = k_mid + Integer::ONE;
        }
    }
    Err(CertError::UnsupportedOperator)
}

fn isolate_rational_roots(sf: P, total: usize, m: &mut Meter<'_>) -> Result<Vec<Q>> {
    let bound = cauchy_bound(&sf, m)?;
    let scale = Q::integer_lead_scale(&sf, m.bits())?;
    let two = Q::from_pair(2, 1, m.bits())?;
    let mut distinct = Vec::with_capacity(total);
    let mut stack = vec![(sf, bound.neg(), bound, total as isize)];
    while let Some((cur, lo, hi, count)) = stack.pop() {
        m.pay(1, 0)?;
        if count == 1 {
            distinct.push(grid_search_root(&cur, &lo, &hi, &scale, m)?);
            continue;
        }
        let mid = lo.checked_add(&hi, m.bits())?.checked_div(&two, m.bits())?;
        let sm = m.eval(&cur, &mid)?;
        if sm == 0 {
            distinct.push(mid.clone());
            let def = m.divide(&cur, &[mid.neg(), Q::one()])?.0;
            let left_c = if def.len() > 1 {
                tarski(&def, None, Some((&lo, &mid)), m)?
            } else {
                0
            };
            let right_c = count - 1 - left_c;
            if right_c > 0 {
                stack.push((def.clone(), mid.clone(), hi, right_c));
            }
            if left_c > 0 {
                stack.push((def, lo, mid, left_c));
            }
        } else {
            let left_c = tarski(&cur, None, Some((&lo, &mid)), m)?;
            let right_c = count - left_c;
            if right_c > 0 {
                stack.push((cur.clone(), mid.clone(), hi, right_c));
            }
            if left_c > 0 {
                stack.push((cur, lo, mid, left_c));
            }
        }
    }
    Ok(distinct)
}

/// Extract every real root of `poly`, requiring every real root to be rational.
/// Fails closed if any real root is irrational.
pub(super) fn extract_rational_roots(poly: &[Q], m: &mut Meter<'_>) -> Result<(i8, Vec<(Q, u32)>)> {
    if poly.is_empty() {
        return Ok((0, Vec::new()));
    }
    if poly.len() == 1 {
        return Ok((poly[0].sign_i8(), Vec::new()));
    }
    let sf = m.square_free(poly)?;
    let total = root_count(&sf, m)?;
    if total == 0 {
        return Ok((poly.last().map_or(0, Q::sign_i8), Vec::new()));
    }
    let distinct = isolate_rational_roots(sf, total, m)?;
    let mut cur = poly.to_vec();
    let mut roots = Vec::with_capacity(distinct.len());
    for r in distinct {
        let lin = [r.neg(), Q::one()];
        let mut mult = 0u32;
        while cur.len() > 1 {
            let (q, rem) = m.divide(&cur, &lin)?;
            if !rem.is_empty() {
                break;
            }
            cur = q;
            mult += 1;
        }
        if mult == 0 {
            return Err(CertError::UnsupportedOperator);
        }
        roots.push((r, mult));
    }
    if cur.len() > 1 && root_count(&m.square_free(&cur)?, m)? > 0 {
        return Err(CertError::UnsupportedOperator);
    }
    Ok((cur.last().map_or(0, Q::sign_i8), roots))
}

/// Sign of `log_{base}(arg) - target` on every cell of `line`.
pub(super) fn atom_minus_rat(
    arg: &Value,
    base: Option<&Value>,
    target: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    let a_signs = factor_signs(arg, line, m)?;
    let b_signs = base.map(|b| factor_signs(b, line, m)).transpose()?;
    if target.is_zero() {
        return Ok(match b_signs {
            None => a_signs,
            Some(bs) => a_signs
                .into_iter()
                .zip(bs)
                .map(|(a, b)| a.zip(b.filter(|&v| v != 0)).map(|(x, y)| x * y))
                .collect(),
        });
    }
    let (Some(base_val), Some(bs)) = (base, b_signs) else {
        return Err(CertError::UnsupportedOperator);
    };
    let inv = Q::one().checked_div(target, m.bits())?;
    let disp = ratio_minus_one(arg, base_val, &inv, line, m)?;
    let t_sign = target.sign_i8();
    m.pay(line.len(), line.len().saturating_mul(2))?;
    Ok(a_signs
        .into_iter()
        .zip(bs)
        .zip(disp)
        .map(|((a, b), d)| {
            let _ = a?;
            let _ = b.filter(|&v| v != 0)?;
            d.map(|v| t_sign * v)
        })
        .collect())
}

pub(super) fn eval_log_poly_signs(
    poly: &[Q],
    arg: &Value,
    base: Option<&Value>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    if poly.len() <= 1 {
        let s = poly.first().map_or(0, Q::sign_i8);
        m.pay(line.len(), line.len().saturating_mul(2))?;
        return Ok(vec![Some(s); line.len()]);
    }
    let (cof_sign, roots) = extract_rational_roots(poly, m)?;
    let atom_def = atom_minus_rat(arg, base, &Q::zero(), line, m)?;
    m.pay(line.len(), line.len().saturating_mul(4))?;
    if cof_sign == 0 {
        return Ok(atom_def.into_iter().map(|s| s.map(|_| 0)).collect());
    }
    let mut signs: Vec<Option<i8>> = atom_def.into_iter().map(|s| s.map(|_| cof_sign)).collect();
    for (r, mult) in roots {
        let diff = atom_minus_rat(arg, base, &r, line, m)?;
        for (slot, d) in signs.iter_mut().zip(diff) {
            let Some(dv) = d else {
                *slot = None;
                continue;
            };
            if let Some(s) = slot {
                if dv == 0 {
                    *s = 0;
                } else if !mult.is_multiple_of(2) && dv < 0 {
                    *s = -*s;
                }
            }
        }
    }
    Ok(signs)
}
