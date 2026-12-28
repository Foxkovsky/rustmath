//! Independent replay for same-base logarithmic rational functions `P(l)/Q(l)`
//! and `|P(l)/Q(l)|` in `l = log_B(A(x))`, preserving all cancelled guards.
use super::super::super::arithmetic::{P, constant};
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};
use super::align::{
    MAX_DEGREE, compose_poly, copy_algebraic, express_atom_in_template, intersect_mask, ratio_opt,
    same_algebraic,
};
use super::product::{LinearTerm, LogProduct};
use super::roots::{atom_minus_rat, eval_log_poly_signs};
use crate::poly_q;

#[derive(Debug)]
pub(super) struct LogRational {
    pub(super) base: Option<Value>,
    pub(super) arg: Value,
    pub(super) num: P,
    pub(super) den: P,
    pub(super) guards: Vec<P>,
    pub(super) abs: bool,
    pub(super) valid: Vec<bool>,
}

fn push_guard(guards: &mut Vec<P>, p: &[Q], m: &mut Meter<'_>) -> Result<bool> {
    if p.is_empty() {
        return Ok(false);
    }
    if p.len() == 1 {
        return Ok(true);
    }
    let sf = m.square_free(p)?;
    if !guards.contains(&sf) {
        Scalar::charge_copy(&sf, m)?;
        guards.push(sf);
    }
    Ok(true)
}

fn invalidate(valid: &mut [bool]) {
    valid.fill(false);
}

fn poly_deg(p: &[Q]) -> usize {
    p.len().saturating_sub(1)
}

impl LogRational {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        Scalar::charge_copy(&self.num, m)?;
        Scalar::charge_copy(&self.den, m)?;
        for g in &self.guards {
            Scalar::charge_copy(g, m)?;
        }
        m.pay(self.valid.len(), self.valid.len())?;
        Ok(Self {
            base: self
                .base
                .as_ref()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            arg: copy_algebraic(&self.arg, m)?,
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            abs: self.abs,
            valid: self.valid.clone(),
        })
    }

    pub(super) fn atom(
        base: Option<Value>,
        arg: Value,
        valid: Vec<bool>,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        m.pay(valid.len(), size_of::<Self>() + valid.len())?;
        Ok(Self {
            base,
            arg,
            num: vec![Q::zero(), Q::one()],
            den: vec![Q::one()],
            guards: Vec::new(),
            abs: false,
            valid,
        })
    }

    pub(super) fn constant_like(&self, c: Q, mask: &[bool], m: &mut Meter<'_>) -> Result<Self> {
        m.pay(mask.len(), size_of::<Self>() + mask.len())?;
        Ok(Self {
            base: self
                .base
                .as_ref()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            arg: copy_algebraic(&self.arg, m)?,
            num: constant(c),
            den: vec![Q::one()],
            guards: Vec::new(),
            abs: false,
            valid: mask.to_vec(),
        })
    }

    pub(super) fn negate(mut self, m: &mut Meter<'_>) -> Result<Self> {
        if self.abs {
            return Err(CertError::UnsupportedOperator);
        }
        m.pay(self.num.len(), 0)?;
        self.num.iter_mut().for_each(|c| *c = c.neg());
        Ok(self)
    }

    pub(super) fn apply_abs(mut self) -> Self {
        self.abs = true;
        self
    }

    fn normalize(&mut self, m: &mut Meter<'_>) -> Result<()> {
        if self.den.is_empty() {
            invalidate(&mut self.valid);
            self.num = vec![];
            self.den = vec![Q::one()];
            return Ok(());
        }
        if self.num.is_empty() {
            if !push_guard(&mut self.guards, &self.den, m)? {
                invalidate(&mut self.valid);
            }
            self.den = vec![Q::one()];
            return Ok(());
        }
        let g = m.gcd(self.num.clone(), self.den.clone())?;
        if g.len() > 1 {
            if !push_guard(&mut self.guards, &g, m)? {
                invalidate(&mut self.valid);
                return Ok(());
            }
            self.num = m.divide(&self.num, &g)?.0;
            self.den = m.divide(&self.den, &g)?.0;
        }
        if let Some(lead) = self.den.last().cloned() {
            let inv = Q::one().checked_div(&lead, m.bits())?;
            self.num = poly_q::poly_scale(&inv, &self.num, m.bits())?;
            self.den = poly_q::poly_scale(&inv, &self.den, m.bits())?;
        }
        if poly_deg(&self.num) > MAX_DEGREE || poly_deg(&self.den) > MAX_DEGREE {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(())
    }

    pub(super) fn align_rational(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if same_algebraic(&self.arg, &other.arg, m)?
            && ratio_opt(self.base.as_ref(), other.base.as_ref(), m)?.is_some_and(|k| k == Q::one())
        {
            return other.duplicate(m).map(Some);
        }
        let Some((sub_n, sub_d)) = express_atom_in_template(
            &other.arg,
            other.base.as_ref(),
            &self.arg,
            self.base.as_ref(),
            line,
            m,
        )?
        else {
            return Ok(None);
        };
        let mut valid = other.valid.clone();
        let other_dom: Vec<bool> =
            atom_minus_rat(&other.arg, other.base.as_ref(), &Q::zero(), line, m)?
                .into_iter()
                .map(|s| s.is_some())
                .collect();
        intersect_mask(&mut valid, &other_dom);
        let mut out = Self {
            base: self
                .base
                .as_ref()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            arg: copy_algebraic(&self.arg, m)?,
            num: vec![],
            den: vec![Q::one()],
            guards: Vec::new(),
            abs: other.abs,
            valid,
        };
        if !push_guard(&mut out.guards, &sub_d, m)? {
            invalidate(&mut out.valid);
            return Ok(Some(out));
        }
        let (nn, nd) = compose_poly(&other.num, &sub_n, &sub_d, m)?;
        let (dn, dd) = compose_poly(&other.den, &sub_n, &sub_d, m)?;
        out.num = m.product(&nn, &dd)?;
        out.den = m.product(&nd, &dn)?;
        for g in &other.guards {
            let (gn, _) = compose_poly(g, &sub_n, &sub_d, m)?;
            if !push_guard(&mut out.guards, &gn, m)? {
                invalidate(&mut out.valid);
            }
        }
        out.normalize(m)?;
        Ok(Some(out))
    }

    pub(super) fn align_product(
        &self,
        prod: &LogProduct,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if prod.alg.is_some()
            || (prod.upper.len() != prod.lower.len()
                && !(self.base.is_none() && prod.lower.is_empty()))
        {
            return Ok(None);
        }
        let mask: Vec<bool> = prod.signs.iter().map(Option::is_some).collect();
        let mut out = self.constant_like(prod.scale.clone(), &mask, m)?;
        for i in 0..prod.upper.len() {
            let Some((an, ad)) = express_atom_in_template(
                &prod.upper[i],
                prod.lower.get(i),
                &self.arg,
                self.base.as_ref(),
                line,
                m,
            )?
            else {
                return Ok(None);
            };
            if !push_guard(&mut out.guards, &ad, m)? {
                invalidate(&mut out.valid);
            }
            out.num = m.product(&out.num, &an)?;
            out.den = m.product(&out.den, &ad)?;
        }
        out.normalize(m)?;
        Ok(Some(out))
    }

    pub(super) fn binary(op: Op, l: &Self, r: &Self, m: &mut Meter<'_>) -> Result<Self> {
        if l.abs || r.abs {
            return Err(CertError::UnsupportedOperator);
        }
        let mut valid = l.valid.clone();
        intersect_mask(&mut valid, &r.valid);
        let mut guards = l.guards.clone();
        for g in &r.guards {
            if !push_guard(&mut guards, g, m)? {
                invalidate(&mut valid);
            }
        }
        let (num, den) = match op {
            Op::Add | Op::Subtract => {
                let a = m.product(&l.num, &r.den)?;
                let d = m.product(&r.num, &l.den)?;
                (
                    m.combine(&a, &d, op == Op::Subtract)?,
                    m.product(&l.den, &r.den)?,
                )
            }
            Op::Multiply => (m.product(&l.num, &r.num)?, m.product(&l.den, &r.den)?),
            Op::Divide => {
                if !push_guard(&mut guards, &r.den, m)? || !push_guard(&mut guards, &r.num, m)? {
                    invalidate(&mut valid);
                }
                (m.product(&l.num, &r.den)?, m.product(&l.den, &r.num)?)
            }
            _ => return Err(CertError::UnsupportedOperator),
        };
        let mut out = Self {
            base: l.base.as_ref().map(|x| copy_algebraic(x, m)).transpose()?,
            arg: copy_algebraic(&l.arg, m)?,
            num,
            den,
            guards,
            abs: false,
            valid,
        };
        out.normalize(m)?;
        Ok(out)
    }

    pub(super) fn pow_int(mut self, n: i64, m: &mut Meter<'_>) -> Result<Self> {
        if n == 0 {
            if !push_guard(&mut self.guards, &self.num, m)?
                || !push_guard(&mut self.guards, &self.den, m)?
            {
                invalidate(&mut self.valid);
            }
            self.num = vec![Q::one()];
            self.den = vec![Q::one()];
            self.abs = false;
            return Ok(self);
        }
        let mag = u32::try_from(n.unsigned_abs()).map_err(|_| CertError::UnsupportedOperator)?;
        if mag as usize > MAX_DEGREE {
            return Err(CertError::UnsupportedOperator);
        }
        if n < 0 && !push_guard(&mut self.guards, &self.num, m)? {
            invalidate(&mut self.valid);
        }
        let (bn, bd) = if n < 0 {
            (self.den, self.num)
        } else {
            (self.num, self.den)
        };
        if poly_deg(&bn).saturating_mul(mag as usize) > MAX_DEGREE
            || poly_deg(&bd).saturating_mul(mag as usize) > MAX_DEGREE
        {
            return Err(CertError::UnsupportedOperator);
        }
        self.num = m.power(&bn, mag)?;
        self.den = m.power(&bd, mag)?;
        if n % 2 == 0 {
            self.abs = false;
        }
        self.normalize(m)?;
        Ok(self)
    }

    pub(super) fn as_linear_term(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<LinearTerm>> {
        if self.abs || !self.guards.is_empty() || self.den != [Q::one()] || self.num.len() != 2 {
            return Ok(None);
        }
        let valid = self.defined_mask(line, m)?;
        Ok(Some(LinearTerm {
            scale: self.num[1].clone(),
            base: self
                .base
                .as_ref()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            arg: copy_algebraic(&self.arg, m)?,
            shift: self.num[0].clone(),
            valid,
        }))
    }

    pub(super) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        let mut ok = self.valid.clone();
        for g in self.guards.iter().chain(std::iter::once(&self.den)) {
            let gs = eval_log_poly_signs(g, &self.arg, self.base.as_ref(), line, m)?;
            for (v, s) in ok.iter_mut().zip(gs) {
                *v &= s.is_some_and(|x| x != 0);
            }
        }
        Ok(ok)
    }

    pub(super) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let ok = self.defined_mask(line, m)?;
        let ns = eval_log_poly_signs(&self.num, &self.arg, self.base.as_ref(), line, m)?;
        let ds = eval_log_poly_signs(&self.den, &self.arg, self.base.as_ref(), line, m)?;
        m.pay(line.len(), line.len().saturating_mul(4))?;
        Ok(ok
            .into_iter()
            .zip(ns)
            .zip(ds)
            .map(|((v, n), d)| {
                if !v {
                    return None;
                }
                let s = n? * d.filter(|&x| x != 0)?;
                Some(if self.abs { s.abs() } else { s })
            })
            .collect())
    }

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let rhs = self.constant_like(level.clone(), &vec![true; line.len()], m)?;
        let cells = Self::compare(self, &rhs, line, m)?;
        Ok(cells
            .into_iter()
            .map(|c| (c.left && c.right).then_some(c.difference))
            .collect())
    }

    pub(super) fn compare(
        a: &Self,
        d: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let left_ok = a.defined_mask(line, m)?;
        let right_ok = d.defined_mask(line, m)?;
        let plain_l = Self {
            abs: false,
            ..a.duplicate(m)?
        };
        let plain_r = Self {
            abs: false,
            ..d.duplicate(m)?
        };
        let diffs = match (a.abs, d.abs) {
            (false, false) => Self::binary(Op::Subtract, &plain_l, &plain_r, m)?.signs(line, m)?,
            (true, true) => {
                let ds = Self::binary(Op::Subtract, &plain_l, &plain_r, m)?.signs(line, m)?;
                let ss = Self::binary(Op::Add, &plain_l, &plain_r, m)?.signs(line, m)?;
                ds.into_iter()
                    .zip(ss)
                    .map(|(x, y)| x.zip(y).map(|(u, v)| u * v))
                    .collect()
            }
            (true, false) => compare_abs_plain(&plain_l, &plain_r, line, m)?,
            (false, true) => compare_abs_plain(&plain_r, &plain_l, line, m)?
                .into_iter()
                .map(|s| s.map(|v| -v))
                .collect(),
        };
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let mut out = Vec::with_capacity(line.len());
        for i in 0..line.len() {
            let difference = if left_ok[i] && right_ok[i] {
                diffs[i].ok_or(CertError::ProblemConclusionMismatch)?
            } else {
                0
            };
            out.push(OrderingCell {
                left: left_ok[i],
                right: right_ok[i],
                difference,
            });
        }
        Ok(out)
    }
}

fn compare_abs_plain(
    abs_side: &LogRational,
    plain_side: &LogRational,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    let ps = plain_side.signs(line, m)?;
    let mut abs_signs: Option<Vec<Option<i8>>> = None;
    let mut sq_signs: Option<Vec<Option<i8>>> = None;
    let mut out = Vec::with_capacity(line.len());
    for (i, p) in ps.into_iter().enumerate() {
        let Some(p_val) = p else {
            out.push(None);
            continue;
        };
        if p_val < 0 {
            out.push(Some(1));
        } else if p_val == 0 {
            if abs_signs.is_none() {
                abs_signs = Some(abs_side.signs(line, m)?);
            }
            out.push(abs_signs.as_ref().and_then(|v| v[i]).map(i8::abs));
        } else {
            if sq_signs.is_none() {
                let ds =
                    LogRational::binary(Op::Subtract, abs_side, plain_side, m)?.signs(line, m)?;
                let ss = LogRational::binary(Op::Add, abs_side, plain_side, m)?.signs(line, m)?;
                sq_signs = Some(
                    ds.into_iter()
                        .zip(ss)
                        .map(|(x, y)| x.zip(y).map(|(u, v)| u * v))
                        .collect(),
                );
            }
            out.push(sq_signs.as_ref().and_then(|v| v[i]));
        }
    }
    Ok(out)
}
