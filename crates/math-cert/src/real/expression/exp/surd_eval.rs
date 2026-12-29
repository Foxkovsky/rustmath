//! Sign evaluation, domain masking, and exact `Q(sqrt(d))` comparison
//! for `SurdExp` in `math-cert`.
use super::super::levels;
use super::super::same_base::poly_deg;
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};
use super::alg::{alg_defined_mask, intersect_valid};
use super::poly::MAX_EXP_DEG;
use super::surd::SurdExp;
use super::surd_base::QuadBase;
use super::surd_extract::extract_const_in_field;
use crate::poly_q;

impl SurdExp {
    fn eval_poly(
        &self,
        p: &[Q],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        self.field_signs(levels::count(p, true, m)?, p, &[], line, m)
    }

    /// The norm can vanish solely on the conjugate branch. Determine the
    /// order directly in A + sqrt(d) C at this exact field element.
    fn order(&self, a: &[Q], c: &[Q], z: (&Q, &Q), m: &mut Meter<'_>) -> Result<usize> {
        let d = Q::from_pair(self.base.d, 1, m.bits())?;
        m.coefficients(a.len())?;
        m.coefficients(c.len())?;
        let (mut aa, mut cc) = (a.to_vec(), c.to_vec());
        for n in 0..a.len().max(c.len()) {
            let (va, vb) = self.base.eval_poly(&aa, z, m)?;
            let (ca, cb) = self.base.eval_poly(&cc, z, m)?;
            let x = va.checked_add(&cb.checked_mul(&d, m.bits())?, m.bits())?;
            if !x.is_zero() || !vb.checked_add(&ca, m.bits())?.is_zero() {
                return Ok(n);
            }
            aa = m.derivative(&aa)?;
            cc = m.derivative(&cc)?;
        }
        Err(CertError::CompletenessUnproved)
    }

    fn field_signs(
        &self,
        count: usize,
        a: &[Q],
        c: &[Q],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let delta = self.base.a.checked_sub(&Q::one(), m.bits())?;
        if QuadBase::sign_q(&delta, &self.base.b, self.base.d, m.bits())? != 1 {
            return Err(CertError::CompletenessUnproved);
        }
        let degree = poly_deg(a).max(poly_deg(c));
        let lead = QuadBase::sign_q(
            a.get(degree).unwrap_or(&Q::zero()),
            c.get(degree).unwrap_or(&Q::zero()),
            self.base.d,
            m.bits(),
        )?;
        levels::signs(
            count,
            lead,
            line,
            m,
            |level, m| {
                let (n, d) = level.exponent()?;
                if d != 1 || n.unsigned_abs() > 16 {
                    return Ok(None);
                }
                let (u, v) = self.base.pow_int(n, m)?;
                Ok(Some(self.order(a, c, (&u, &v), m)?))
            },
            |level, m| levels::compare_exponent(&self.exp, level, line, m),
        )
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
        let h = m.product(&a_poly, &c_poly)?;
        let count = levels::selected_count(&norm, &h, m)?;
        let num = self.field_signs(count, &a_poly, &c_poly, line, m)?;
        valid
            .into_iter()
            .zip(ds)
            .zip(num)
            .map(|((ok, den), n)| {
                if !ok {
                    return Ok(OrderingCell {
                        left: flip < 0,
                        right: flip > 0,
                        difference: 0,
                    });
                }
                let d = den
                    .filter(|&s| s != 0)
                    .ok_or(CertError::CompletenessUnproved)?;
                let sign = n.ok_or(CertError::CompletenessUnproved)?;
                Ok(OrderingCell {
                    left: true,
                    right: true,
                    difference: flip * sign * d,
                })
            })
            .collect()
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
