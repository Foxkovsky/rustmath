//! Sign evaluation, domain masking, and exact `Q(sqrt(d))` comparison
//! for `SurdExp` in `math-cert`.
use super::super::same_base::poly_deg;
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};
use super::alg::{alg_defined_mask, const_alg, intersect_valid};
use super::poly::MAX_EXP_DEG;
use super::surd::SurdExp;
use super::surd_base::{QuadBase, factor_surd_poly};
use super::surd_extract::extract_const_in_field;
use crate::poly_q;

fn eval_quad_cell_sign(
    i: usize,
    cmps: &[Vec<OrderingCell>],
    root_signs: &[i8],
    int_signs: &[i8],
) -> Result<i8> {
    let mut at_root: Option<usize> = None;
    let mut seg = cmps.len();
    let mut seen_nonpos = false;
    for (j, cmp) in cmps.iter().enumerate() {
        if !cmp[i].left || !cmp[i].right {
            return Err(CertError::CompletenessUnproved);
        }
        match cmp[i].difference {
            1 if !seen_nonpos => {}
            0 if !seen_nonpos && at_root.is_none() => {
                at_root = Some(j);
                seen_nonpos = true;
            }
            -1 => {
                if !seen_nonpos {
                    seg = j;
                    seen_nonpos = true;
                }
            }
            _ => return Err(CertError::NonCanonicalWitness),
        }
    }
    Ok(match at_root {
        Some(j) => root_signs[j],
        None => int_signs[seg],
    })
}

impl SurdExp {
    fn eval_poly(
        &self,
        p: &[Q],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let Some((roots, rem_sign)) = factor_surd_poly(p, &self.base, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let mut out = vec![Some(rem_sign); line.len()];
        let bits = m.bits();
        for (root_m, mult) in roots {
            let target = const_alg(Q::from_pair(root_m, 1, bits)?, line);
            let cmp = self.exp.compare(&target, line, m)?;
            let even = mult.is_multiple_of(2);
            for (slot, c) in out.iter_mut().zip(cmp) {
                *slot = if c.left && c.right {
                    slot.map(|acc| {
                        acc * if even {
                            c.difference.abs()
                        } else {
                            c.difference
                        }
                    })
                } else {
                    None
                };
            }
        }
        Ok(out)
    }

    fn den_signs_and_valid(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<(Vec<bool>, Vec<Option<i8>>)> {
        let mut valid = intersect_valid(&self.valid, &alg_defined_mask(&self.exp, line, m)?, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok((valid, vec![None; line.len()]));
        }
        let check_nz = |valid: &mut [bool], signs: &[Option<i8>]| -> Result<()> {
            for (v, &s) in valid.iter_mut().zip(signs) {
                match (*v, s) {
                    (true, Some(0)) => *v = false,
                    (true, None) => return Err(CertError::CompletenessUnproved),
                    _ => {}
                }
            }
            Ok(())
        };
        for g in &self.guards {
            check_nz(&mut valid, &self.eval_poly(g, line, m)?)?;
        }
        let ds = self.eval_poly(&self.den, line, m)?;
        check_nz(&mut valid, &ds)?;
        Ok((valid, ds))
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let (valid, ds) = self.den_signs_and_valid(line, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok(vec![None; line.len()]);
        }
        let ns = if self.num.is_empty() {
            vec![Some(0); line.len()]
        } else {
            self.eval_poly(&self.num, line, m)?
        };
        Ok(valid
            .into_iter()
            .zip(ns)
            .zip(ds)
            .map(|((ok, n), d)| ok.then(|| n.zip(d).map(|(a, b)| a * b)).flatten())
            .collect())
    }

    pub(in crate::real) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        Ok(self.den_signs_and_valid(line, m)?.0)
    }

    fn filter_true_quad_roots(
        &self,
        a_poly: &[Q],
        c_poly: &[Q],
        roots: &[(i64, usize)],
        m: &mut Meter<'_>,
    ) -> Result<Vec<(i64, Q, Q)>> {
        let bits = m.bits();
        let dq = Q::from_pair(self.base.d, 1, bits)?;
        let mut true_roots = Vec::with_capacity(roots.len());
        for &(mk, _) in roots {
            let (ax, bx) = self.base.pow_int(mk, m)?;
            let (va, vb) = self.base.eval_poly(a_poly, (&ax, &bx), m)?;
            let (ca, cb) = self.base.eval_poly(c_poly, (&ax, &bx), m)?;
            let tot_a = va.checked_add(&cb.checked_mul(&dq, bits)?, bits)?;
            let tot_b = vb.checked_add(&ca, bits)?;
            if tot_a.is_zero() && tot_b.is_zero() {
                true_roots.push((mk, ax, bx));
            }
        }
        Ok(true_roots)
    }

    fn build_quad_int_signs(
        &self,
        a_poly: &[Q],
        c_poly: &[Q],
        true_roots: &[(i64, Q, Q)],
        m: &mut Meter<'_>,
    ) -> Result<Vec<i8>> {
        let bits = m.bits();
        let mut int_signs = Vec::with_capacity(true_roots.len() + 1);
        for seg in 0..=true_roots.len() {
            let lo = seg
                .checked_sub(1)
                .map(|i| (&true_roots[i].1, &true_roots[i].2));
            let hi = true_roots.get(seg).map(|(_, a, b)| (a, b));
            let Some(q) = QuadBase::sample_between(lo, hi, self.base.d, m)? else {
                return Err(CertError::CompletenessUnproved);
            };
            let aq = QuadBase::eval_poly_q(a_poly, &q, bits)?;
            let cq = QuadBase::eval_poly_q(c_poly, &q, bits)?;
            let s = QuadBase::sign_q(&aq, &cq, self.base.d, bits)?;
            if s == 0 {
                return Err(CertError::NonCanonicalWitness);
            }
            int_signs.push(s);
        }
        Ok(int_signs)
    }

    fn compare_quad_const(
        &self,
        c_a: &Q,
        c_b: &Q,
        flip: i8,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let (valid, ds) = self.den_signs_and_valid(line, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok(vec![
                OrderingCell {
                    left: flip < 0,
                    right: flip > 0,
                    difference: 0,
                };
                line.len()
            ]);
        }
        let bits = m.bits();
        let a_poly = m.combine(&self.num, &poly_q::poly_scale(c_a, &self.den, bits)?, true)?;
        let c_poly = poly_q::poly_scale(&c_b.neg(), &self.den, bits)?;
        if 2 * poly_deg(&a_poly).max(poly_deg(&c_poly)) > MAX_EXP_DEG {
            return Err(CertError::UnsupportedOperator);
        }
        let dq = Q::from_pair(self.base.d, 1, bits)?;
        let a2 = m.product(&a_poly, &a_poly)?;
        let c2 = m.product(&c_poly, &c_poly)?;
        let norm = m.combine(&a2, &poly_q::poly_scale(&dq, &c2, bits)?, true)?;
        let Some((roots, _)) = factor_surd_poly(&norm, &self.base, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let true_roots = self.filter_true_quad_roots(&a_poly, &c_poly, &roots, m)?;
        let int_signs = self.build_quad_int_signs(&a_poly, &c_poly, &true_roots, m)?;
        let root_signs = vec![0i8; true_roots.len()];
        let mut cmps = Vec::with_capacity(true_roots.len());
        for &(mk, _, _) in &true_roots {
            cmps.push(
                self.exp
                    .compare(&const_alg(Q::from_pair(mk, 1, bits)?, line), line, m)?,
            );
        }
        assemble_quad_cells(&valid, &ds, &cmps, &root_signs, &int_signs, flip)
    }

    pub(in crate::real) fn compare_values(
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        if let Value::SurdExp(s) = lhs
            && let Some((ca, cb, d)) = extract_const_in_field(rhs, m)?
            && d == s.base.d
        {
            return s.compare_quad_const(&ca, &cb, 1, line, m);
        }
        if let Value::SurdExp(s) = rhs
            && let Some((ca, cb, d)) = extract_const_in_field(lhs, m)?
            && d == s.base.d
        {
            return s.compare_quad_const(&ca, &cb, -1, line, m);
        }
        let l_def = alg_defined_mask(lhs, line, m)?;
        let r_def = alg_defined_mask(rhs, line, m)?;
        let diff = Self::combine(Op::Subtract, lhs, rhs, line, m)?;
        let ds = diff.signs(line, m)?;
        m.pay(line.len(), line.len().saturating_mul(8))?;
        (0..line.len())
            .map(|i| {
                let (left, right) = (l_def[i], r_def[i]);
                let difference = if left && right {
                    ds[i].ok_or(CertError::CompletenessUnproved)?
                } else {
                    0
                };
                Ok(OrderingCell {
                    left,
                    right,
                    difference,
                })
            })
            .collect()
    }
}

fn assemble_quad_cells(
    valid: &[bool],
    ds: &[Option<i8>],
    cmps: &[Vec<OrderingCell>],
    root_signs: &[i8],
    int_signs: &[i8],
    flip: i8,
) -> Result<Vec<OrderingCell>> {
    (0..valid.len())
        .map(|i| {
            if !valid[i] {
                return Ok(OrderingCell {
                    left: flip < 0,
                    right: flip > 0,
                    difference: 0,
                });
            }
            let d_sign = ds[i].ok_or(CertError::CompletenessUnproved)?;
            if d_sign == 0 {
                return Err(CertError::NonCanonicalWitness);
            }
            let num_s = eval_quad_cell_sign(i, cmps, root_signs, int_signs)?;
            Ok(OrderingCell {
                left: true,
                right: true,
                difference: flip * num_s * d_sign,
            })
        })
        .collect()
}
