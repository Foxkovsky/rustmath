//! Checked exponentials `N(t) / D(t)` in `t = B^{exp(x)} > 0` for constant
//! positive quadratic irrational base `B = a + b*sqrt(d) > 1` in `math-cert`.
use super::super::super::arithmetic::{P, constant};
use super::super::same_base::{monic, poly_deg};
use super::super::{CertError, Meter, Op, Q, Result, SignDomain, Value};
use super::alg::{
    affine_relation, alg_binary, alg_defined_mask, alg_scale, copy_alg, intersect_valid,
    is_exp_operand, plain_const_with_mask, strict_const,
};
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, gcd_compress, poly_bits_ok, push_guard, rat_poly_int_power,
    strip_zero_roots, subst_monomial, unit_monomial,
};
use super::surd_base::{QuadBase, reduced_q};
use super::surd_extract::{BaseExtract, extract_base};
use super::{Exp, Factored};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

#[derive(Debug)]
pub(in crate::real) struct SurdExp {
    pub(super) base: QuadBase,
    pub(super) exp: Box<Value>,
    pub(super) num: P,
    pub(super) den: P,
    pub(super) guards: Vec<P>,
    pub(in crate::real::expression) valid: Vec<bool>,
}

fn combine_poly_frac(
    op: Op,
    a: &SurdExp,
    d: &SurdExp,
    guards: &mut Vec<P>,
    m: &mut Meter<'_>,
) -> Result<Option<(P, P)>> {
    let (num, den) = match op {
        Op::Add | Op::Subtract => {
            let t1 = m.product(&a.num, &d.den)?;
            let t2 = m.product(&d.num, &a.den)?;
            (
                m.combine(&t1, &t2, op == Op::Subtract)?,
                m.product(&a.den, &d.den)?,
            )
        }
        Op::Multiply => (m.product(&a.num, &d.num)?, m.product(&a.den, &d.den)?),
        Op::Divide => {
            if !push_guard(guards, &d.den, m)? {
                return Ok(None);
            }
            (m.product(&a.num, &d.den)?, m.product(&a.den, &d.num)?)
        }
        _ => return Err(CertError::UnsupportedOperator),
    };
    if poly_deg(&num) > MAX_EXP_DEG || poly_deg(&den) > MAX_EXP_DEG {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(Some((num, den)))
}

impl SurdExp {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        super::super::Scalar::charge_copy(&self.num, m)?;
        super::super::Scalar::charge_copy(&self.den, m)?;
        for g in &self.guards {
            super::super::Scalar::charge_copy(g, m)?;
        }
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        Ok(Self {
            base: self.base.clone(),
            exp: Box::new(copy_alg(&self.exp, m)?),
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            valid: self.valid.clone(),
        })
    }

    pub(in crate::real) fn negate(mut self) -> Self {
        self.num.iter_mut().for_each(|c| *c = c.neg());
        self
    }

    fn invalidate(&mut self) {
        self.valid.fill(false);
    }

    pub(super) fn try_from_power(
        base: &Value,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Value>> {
        if !is_exp_operand(exponent) {
            return Ok(None);
        }
        let Some(ext) = extract_base(base, m)? else {
            return Ok(None);
        };
        let bits = m.bits();
        match ext {
            BaseExtract::RatRoot(r, root_den) => {
                let frac = Q::from_pair(1, i64::from(root_den), bits)?;
                let scaled = alg_scale(exponent, &frac, line, m)?;
                Ok(Some(Exp::from_const_base(&r, &scaled, line, m)?))
            }
            BaseExtract::Surd(raw_base, s_num, s_den) => {
                let Some((canon_base, mult)) = raw_base.canonicalize(bits)? else {
                    return Ok(None);
                };
                let scale_q = reduced_q(s_num * mult, i64::from(s_den), bits)?;
                let scaled = if scale_q == Q::one() {
                    copy_alg(exponent, m)?
                } else {
                    alg_scale(exponent, &scale_q, line, m)?
                };
                let exp_def = alg_defined_mask(&scaled, line, m)?;
                Ok(Some(Value::SurdExp(Box::new(Self {
                    base: canon_base,
                    exp: Box::new(scaled),
                    num: vec![Q::zero(), Q::one()],
                    den: vec![Q::one()],
                    guards: Vec::new(),
                    valid: exp_def,
                }))))
            }
        }
    }

    pub(super) fn normalize(mut self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        if self.den.is_empty() || self.guards.iter().any(Vec::is_empty) {
            self.invalidate();
            return Ok(self);
        }
        if self.num.is_empty() {
            if !push_guard(&mut self.guards, &self.den, m)? {
                self.invalidate();
            }
            self.den = vec![Q::one()];
            return Ok(self);
        }
        let common = m.gcd(self.num.clone(), self.den.clone())?;
        if common.len() > 1 && !push_guard(&mut self.guards, &common, m)? {
            self.invalidate();
            return Ok(self);
        }
        self.num = m.divide(&self.num, &common)?.0;
        self.den = m.divide(&self.den, &common)?.0;
        let k = strip_zero_roots(&self.num)
            .0
            .min(strip_zero_roots(&self.den).0);
        if k > 0 {
            self.num.drain(..k);
            self.den.drain(..k);
        }
        let (g, n, dp, gs) = gcd_compress(&self.num, &self.den, &self.guards, m)?;
        if g > 1 {
            self.num = n;
            self.den = dp;
            self.guards = gs;
            let gq = Q::from_pair(i64::from(g), 1, m.bits())?;
            *self.exp = alg_scale(&self.exp, &gq, line, m)?;
        }
        let lead = self.den.last().ok_or(CertError::NonCanonicalWitness)?;
        let inv = Q::one().checked_div(lead, m.bits())?;
        self.num = poly_q::poly_scale(&inv, &self.num, m.bits())?;
        self.den = monic(&self.den, m)?;
        if !poly_bits_ok(&self.num) || !poly_bits_ok(&self.den) {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(self)
    }

    fn is_unit_monomial(&self) -> bool {
        self.guards.is_empty()
            && self.den == [Q::one()]
            && self.num.len() == 2
            && self.num[0].is_zero()
            && self.num[1] == Q::one()
    }

    pub(super) fn power_value(
        &self,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if let Some(c) = strict_const(exponent, m)? {
            if c.is_zero() {
                let mut out = self.duplicate(m)?;
                if out.num.is_empty()
                    || !push_guard(&mut out.guards, &out.num, m)?
                    || !push_guard(&mut out.guards, &out.den, m)?
                {
                    out.invalidate();
                }
                out.num = vec![Q::one()];
                out.den = vec![Q::one()];
                return out.normalize(line, m);
            }
            let (p, q) = c.exponent()?;
            if q == 1 {
                return self.int_power(p, line, m);
            }
            if self.is_unit_monomial() && q <= MAX_ALIGN_SCALE {
                let mut out = self.duplicate(m)?;
                *out.exp = alg_scale(&out.exp, &c, line, m)?;
                return Ok(out);
            }
            return Err(CertError::UnsupportedOperator);
        }
        if self.is_unit_monomial() && is_exp_operand(exponent) {
            let exp_def = alg_defined_mask(exponent, line, m)?;
            let mut out = self.duplicate(m)?;
            out.valid = intersect_valid(&out.valid, &exp_def, m)?;
            let prod = alg_binary(Op::Multiply, &out.exp, exponent, line, m)?;
            if !is_exp_operand(&prod) {
                return Err(CertError::UnsupportedOperator);
            }
            *out.exp = prod;
            return Ok(out);
        }
        Err(CertError::UnsupportedOperator)
    }

    pub(super) fn int_power(
        &self,
        k: i64,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut out = self.duplicate(m)?;
        if !rat_poly_int_power(&mut out.num, &mut out.den, &mut out.guards, k, m)? {
            out.invalidate();
            return Ok(out);
        }
        out.normalize(line, m)
    }

    fn apply_power_subst(&mut self, power: i32, m: &mut Meter<'_>) -> Result<bool> {
        let (Some((rn, sn)), Some((rd, sd))) = (
            subst_monomial(&self.num, &Q::one(), power, m)?,
            subst_monomial(&self.den, &Q::one(), power, m)?,
        ) else {
            return Ok(false);
        };
        let mut gs = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            let Some((gp, _)) = subst_monomial(g, &Q::one(), power, m)? else {
                return Ok(false);
            };
            gs.push(gp);
        }
        let diff = sn - sd;
        self.num = if diff > 0 {
            m.product(&rn, &unit_monomial(diff as usize))?
        } else {
            rn
        };
        self.den = if diff < 0 {
            m.product(&rd, &unit_monomial((-diff) as usize))?
        } else {
            rd
        };
        self.guards = gs;
        Ok(true)
    }

    fn align_pair(
        lhs: &mut Self,
        rhs: &mut Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        let Some((b0, k1, k2)) = lhs.base.align_bases(&rhs.base, m)? else {
            return Ok(false);
        };
        let Some((alpha, beta)) = affine_relation(&lhs.exp, &rhs.exp, line, m)? else {
            return Ok(false);
        };
        if !beta.is_zero() {
            return Ok(false);
        }
        let Ok((u, v)) = alpha.exponent() else {
            return Ok(false);
        };
        if u == 0 || v == 0 || v > MAX_ALIGN_SCALE || u.unsigned_abs() > u64::from(MAX_ALIGN_SCALE)
        {
            return Ok(false);
        }
        let (Some(e1_raw), Some(e2_raw)) = (k1.checked_mul(i64::from(v)), k2.checked_mul(u)) else {
            return Ok(false);
        };
        let g_i64 = i64::try_from(e1_raw.unsigned_abs().gcd(e2_raw.unsigned_abs())).unwrap_or(1);
        let (e1, e2) = (e1_raw / g_i64, e2_raw / g_i64);
        if e1.unsigned_abs() > u64::from(MAX_ALIGN_SCALE)
            || e2.unsigned_abs() > u64::from(MAX_ALIGN_SCALE)
        {
            return Ok(false);
        }
        let l_def = alg_defined_mask(&lhs.exp, line, m)?;
        lhs.valid = intersect_valid(&lhs.valid, &l_def, m)?;
        let r_def = alg_defined_mask(&rhs.exp, line, m)?;
        rhs.valid = intersect_valid(&rhs.valid, &r_def, m)?;
        if (e1 != 1 && !lhs.apply_power_subst(e1 as i32, m)?)
            || (e2 != 1 && !rhs.apply_power_subst(e2 as i32, m)?)
        {
            return Ok(false);
        }
        let exp_scale = reduced_q(g_i64, i64::from(v), m.bits())?;
        let common_exp = if exp_scale == Q::one() {
            copy_alg(&lhs.exp, m)?
        } else {
            alg_scale(&lhs.exp, &exp_scale, line, m)?
        };
        lhs.base = b0.clone();
        rhs.base = b0;
        *lhs.exp = copy_alg(&common_exp, m)?;
        *rhs.exp = common_exp;
        Ok(true)
    }

    fn unpack_pair(
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(Self, Self)>> {
        Ok(match (lhs, rhs) {
            (Value::SurdExp(l), Value::SurdExp(r)) => Some((l.duplicate(m)?, r.duplicate(m)?)),
            (Value::SurdExp(l), other) => {
                let Some((c, mask)) = plain_const_with_mask(other, line, m)? else {
                    return Ok(None);
                };
                let mut r = l.constant_like(c, m)?;
                r.valid = mask;
                Some((l.duplicate(m)?, r))
            }
            (other, Value::SurdExp(r)) => {
                let Some((c, mask)) = plain_const_with_mask(other, line, m)? else {
                    return Ok(None);
                };
                let mut l = r.constant_like(c, m)?;
                l.valid = mask;
                Some((l, r.duplicate(m)?))
            }
            _ => None,
        })
    }

    pub(super) fn combine(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let Some((mut a, mut d)) = Self::unpack_pair(lhs, rhs, line, m)? else {
            if matches!(op, Op::Multiply | Op::Divide) {
                return Ok(Value::Factored(Box::new(Factored::combine(
                    op, lhs, rhs, line, m,
                )?)));
            }
            return Err(CertError::UnsupportedOperator);
        };
        if !Self::align_pair(&mut a, &mut d, line, m)? {
            if matches!(op, Op::Multiply | Op::Divide) {
                return Ok(Value::Factored(Box::new(Factored::combine(
                    op, lhs, rhs, line, m,
                )?)));
            }
            return Err(CertError::UnsupportedOperator);
        }
        let valid = intersect_valid(&a.valid, &d.valid, m)?;
        let mut guards = a.guards.clone();
        for g in &d.guards {
            if !push_guard(&mut guards, g, m)? {
                a.invalidate();
                return Ok(Value::SurdExp(Box::new(a)));
            }
        }
        let Some((num, den)) = combine_poly_frac(op, &a, &d, &mut guards, m)? else {
            a.invalidate();
            return Ok(Value::SurdExp(Box::new(a)));
        };
        let out = Self {
            base: a.base,
            exp: a.exp,
            num,
            den,
            guards,
            valid,
        }
        .normalize(line, m)?;
        Ok(Value::SurdExp(Box::new(out)))
    }

    fn constant_like(&self, c: Q, m: &mut Meter<'_>) -> Result<Self> {
        Ok(Self {
            base: self.base.clone(),
            exp: Box::new(copy_alg(&self.exp, m)?),
            num: constant(c),
            den: vec![Q::one()],
            guards: Vec::new(),
            valid: vec![true; self.valid.len()],
        })
    }
}
