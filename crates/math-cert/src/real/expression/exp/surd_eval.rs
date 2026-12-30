//! Sign evaluation, domain masking, and exact `Q(sqrt(d))` comparison
//! for `SurdExp` in `math-cert`.
use super::super::levels;
use super::super::same_base::poly_deg;
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};
use super::alg::{alg_defined_mask, intersect_valid};
use super::field::extract_const_in_field;
use super::poly::MAX_EXP_DEG;
use super::surd::SurdExp;
use super::surd_base::QuadBase;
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

    fn checked_signs(
        &self,
        num: Option<&[Q]>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let valid = intersect_valid(&self.valid, &alg_defined_mask(&self.exp, line, m)?, m)?;
        super::super::fraction::signs(valid, &self.guards, &self.den, num, m, |p, m| {
            self.eval_poly(p, line, m)
        })
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        self.checked_signs(Some(&self.num), line, m)
    }

    pub(in crate::real) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        Ok(self
            .checked_signs(None, line, m)?
            .iter()
            .map(Option::is_some)
            .collect())
    }

    fn compare_quad_const(
        &self,
        c_a: &Q,
        c_b: &Q,
        flip: i8,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let ds = self.checked_signs(None, line, m)?;
        if ds.iter().all(Option::is_none) {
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
        ds.into_iter()
            .zip(num)
            .map(|(den, n)| {
                let Some(d) = den else {
                    return Ok(OrderingCell {
                        left: flip < 0,
                        right: flip > 0,
                        difference: 0,
                    });
                };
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
            && let Some((ca, cb, d)) = extract_const_in_field(rhs, line, m)?
            && d == s.base.d
        {
            return s.compare_quad_const(&ca, &cb, 1, line, m);
        }
        if let Value::SurdExp(s) = rhs
            && let Some((ca, cb, d)) = extract_const_in_field(lhs, line, m)?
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
