//! Independent replay representation for rational functions of fractional
//! powers of a single rational base `H(x)` in `math-cert`.
use super::super::arithmetic::{P, reduce};
use super::{
    CertError, Form, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value, radical,
    restrict,
};

mod align;
mod branch;
mod eliminate;
mod embed;
mod eval;
mod power;

pub(super) use align::try_binary;
use branch::BranchOut;
pub(super) use branch::{Branch, monic, poly_deg, unit_monomial};
pub(in crate::real) use eval::Images;
pub(super) use eval::{cauchy_bound, has_positive_roots};

pub(super) const MAX_INDEX: u32 = 16;
pub(super) const MAX_DEGREE: usize = 16;

#[derive(Debug, PartialEq, Eq)]
pub(in crate::real) struct SameBase {
    pub(super) base_num: P,
    pub(super) base_den: P,
    pub(super) index: u32,
    pub(super) pos: Option<Branch>,
    pub(super) neg: Option<Branch>,
    pub(super) zero: Option<Q>,
    pub(super) valid: Vec<bool>,
}

impl SameBase {
    pub(super) fn constant_rational(&self, m: &mut Meter<'_>) -> Result<Option<Q>> {
        let mut val: Option<Q> = None;
        for br in [&self.pos, &self.neg].into_iter().flatten() {
            if br.num.len() > 1 || br.den.len() != 1 {
                return Ok(None);
            }
            let num = br.num.first().cloned().unwrap_or_else(Q::zero);
            let c = num.checked_div(&br.den[0], m.bits())?;
            if val.as_ref().is_some_and(|v| v != &c) {
                return Ok(None);
            }
            val = Some(c);
        }
        if let Some(z) = &self.zero
            && val.as_ref().is_some_and(|v| v != z)
        {
            return Ok(None);
        }
        Ok(val.or_else(|| self.zero.clone()))
    }

    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        Scalar::charge_copy(&self.base_num, m)?;
        Scalar::charge_copy(&self.base_den, m)?;
        m.pay(self.valid.len(), self.valid.len())?;
        Ok(Self {
            base_num: self.base_num.clone(),
            base_den: self.base_den.clone(),
            index: self.index,
            pos: self.pos.as_ref().map(|x| x.duplicate(m)).transpose()?,
            neg: self.neg.as_ref().map(|x| x.duplicate(m)).transpose()?,
            zero: self.zero.clone(),
            valid: self.valid.clone(),
        })
    }

    pub(super) fn negate(mut self) -> Self {
        self.pos = self.pos.map(Branch::negate);
        self.neg = self.neg.map(Branch::negate);
        self.zero = self.zero.map(|z| z.neg());
        self
    }

    pub(super) fn abs(mut self, m: &mut Meter<'_>) -> Result<Option<Self>> {
        for slot in [&mut self.pos, &mut self.neg] {
            let Some(br) = slot else { continue };
            if eval::has_positive_roots(&br.num, m)? || eval::has_positive_roots(&br.den, m)? {
                return Ok(None);
            }
            let sn = eliminate::strip_zero_roots(&br.num);
            let sd = eliminate::strip_zero_roots(&br.den);
            if !sn.is_empty() && sn[0].sign_i8() * sd[0].sign_i8() < 0 {
                br.num.iter_mut().for_each(|c| *c = c.neg());
            }
        }
        self.zero = self.zero.map(|z| z.abs());
        Ok(Some(self))
    }

    pub(super) fn from_scalar(
        s: &Scalar,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if usize::try_from(s.form.num).unwrap_or(usize::MAX) > MAX_DEGREE {
            return Ok(None);
        }
        let mut valid = s.valid.clone();
        restrict(&mut valid, &line.signs(&s.q, m)?);
        if s.p.is_empty() || s.q.is_empty() {
            return Ok(None);
        }
        let (raw_num, raw_den) = reduce(&s.p, &s.q, m)?;
        if raw_num.is_empty() {
            return Ok(None);
        }
        let (base_num, base_den, index, pos_sign, neg_sign) = if let Some((u, v, k, sign)) =
            power::extract_base_root(&raw_num, &raw_den, s.form.den, m)?
        {
            let ps = if sign > 0 { s.form.above } else { s.form.below };
            let ns = if (sign > 0) == k.is_multiple_of(2) {
                s.form.above
            } else {
                s.form.below
            };
            (u, v, s.form.den / k, ps, ns)
        } else {
            (raw_num, raw_den, s.form.den, s.form.above, s.form.below)
        };
        if index > MAX_INDEX {
            return Ok(None);
        }
        let exp = i32::try_from(s.form.num).unwrap_or(i32::MAX);
        let one = Q::one();
        let pos = align::branch_from_opt(pos_sign, &one, exp, m)?;
        let neg = align::branch_from_opt(neg_sign, &one, exp, m)?;
        let zero = (base_num.len() > 1).then(Q::zero);
        Ok(Some(Self {
            base_num,
            base_den,
            index,
            pos,
            neg,
            zero,
            valid,
        }))
    }

    pub(super) fn power(mut self, p: i64, q: u32, m: &mut Meter<'_>) -> Result<Option<Self>> {
        if p == 0 {
            for slot in [&mut self.pos, &mut self.neg] {
                if let Some(br) = slot.take() {
                    let mut guards = br.guards;
                    if Branch::push_guard(&mut guards, &br.den, m)?
                        && Branch::push_guard(&mut guards, &br.num, m)?
                    {
                        *slot = Some(Branch {
                            num: vec![Q::one()],
                            den: vec![Q::one()],
                            guards,
                        });
                    }
                }
            }
            self.zero = self.zero.filter(|z| !z.is_zero()).map(|_| Q::one());
            return Ok(Some(self));
        }
        if q == 1 {
            return self.int_power(p, m);
        }
        self.frac_power(p, q, m)
    }

    fn int_power(mut self, p: i64, m: &mut Meter<'_>) -> Result<Option<Self>> {
        let Ok(n) = u32::try_from(p.unsigned_abs()) else {
            return Ok(None);
        };
        for slot in [&mut self.pos, &mut self.neg] {
            if let Some(br) = slot.take() {
                let mut guards = br.guards;
                let (bn, bd) = if p < 0 {
                    if !Branch::push_guard(&mut guards, &br.den, m)?
                        || !Branch::push_guard(&mut guards, &br.num, m)?
                    {
                        continue;
                    }
                    (br.den, br.num)
                } else {
                    (br.num, br.den)
                };
                if poly_deg(&bn).saturating_mul(n as usize) > MAX_DEGREE
                    || poly_deg(&bd).saturating_mul(n as usize) > MAX_DEGREE
                {
                    return Ok(None);
                }
                match Branch::normalize(m.power(&bn, n)?, m.power(&bd, n)?, guards, m)? {
                    BranchOut::Ok(v) => *slot = Some(v),
                    BranchOut::Undefined => *slot = None,
                    BranchOut::TooComplex => return Ok(None),
                }
            }
        }
        self.zero = match self.zero {
            Some(z) if !(z.is_zero() && p <= 0) => Some(rat_pow_signed(&z, p, m)?),
            _ => None,
        };
        Ok(Some(self))
    }

    fn signed_base(&self, sigma: i8) -> P {
        if sigma < 0 {
            self.base_num.iter().map(Q::neg).collect()
        } else {
            self.base_num.clone()
        }
    }

    fn filter_guards(
        &self,
        br: &Branch,
        signed_num: &[Q],
        mask: &mut [bool],
        d_signs: &[i8],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        for g in &br.guards {
            let gs = eval::eval_poly_signs(
                g,
                self.index,
                signed_num,
                &self.base_den,
                mask,
                d_signs,
                line,
                m,
            )?;
            for (ok, s) in mask.iter_mut().zip(gs) {
                if *ok && s == 0 {
                    *ok = false;
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_branch(
        &self,
        sigma: i8,
        br: &Branch,
        mask: &mut [bool],
        d_signs: &[i8],
        out: &mut [Option<i8>],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        if !mask.iter().any(|&v| v) {
            return Ok(());
        }
        let signed_num = self.signed_base(sigma);
        self.filter_guards(br, &signed_num, mask, d_signs, line, m)?;
        if !mask.iter().any(|&v| v) {
            return Ok(());
        }
        let den_s = eval::eval_poly_signs(
            &br.den,
            self.index,
            &signed_num,
            &self.base_den,
            mask,
            d_signs,
            line,
            m,
        )?;
        for (ok, &s) in mask.iter_mut().zip(&den_s) {
            if *ok && s == 0 {
                *ok = false;
            }
        }
        let num_s = eval::eval_poly_signs(
            &br.num,
            self.index,
            &signed_num,
            &self.base_den,
            mask,
            d_signs,
            line,
            m,
        )?;
        for i in 0..out.len() {
            if mask[i] {
                out[i] = Some(num_s[i] * den_s[i]);
            }
        }
        Ok(())
    }

    pub(super) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let n = line.len();
        m.pay(n, n * 4)?;
        let a_signs = line.signs(&self.base_num, m)?;
        let d_signs = line.signs(&self.base_den, m)?;
        let mut pos_mask = vec![false; n];
        let mut neg_mask = vec![false; n];
        let mut out = vec![None; n];
        for i in 0..n {
            if !self.valid[i] || d_signs[i] == 0 {
                continue;
            }
            match a_signs[i] * d_signs[i] {
                0 => out[i] = self.zero.as_ref().map(Q::sign_i8),
                s if s > 0 => pos_mask[i] = self.pos.is_some(),
                _ => neg_mask[i] = self.neg.is_some(),
            }
        }
        if let Some(br) = &self.pos {
            self.eval_branch(1, br, &mut pos_mask, &d_signs, &mut out, line, m)?;
        }
        if let Some(br) = &self.neg {
            self.eval_branch(-1, br, &mut neg_mask, &d_signs, &mut out, line, m)?;
        }
        Ok(out)
    }

    pub(super) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        let n = line.len();
        m.pay(n, n * 4)?;
        let a_signs = line.signs(&self.base_num, m)?;
        let d_signs = line.signs(&self.base_den, m)?;
        let mut pos_mask = vec![false; n];
        let mut neg_mask = vec![false; n];
        let mut defined = vec![false; n];
        for i in 0..n {
            if !self.valid[i] || d_signs[i] == 0 {
                continue;
            }
            match a_signs[i] * d_signs[i] {
                0 => defined[i] = self.zero.is_some(),
                s if s > 0 => pos_mask[i] = self.pos.is_some(),
                _ => neg_mask[i] = self.neg.is_some(),
            }
        }
        for (sigma, branch_opt, mask) in [
            (1i8, &self.pos, &mut pos_mask),
            (-1i8, &self.neg, &mut neg_mask),
        ] {
            let Some(br) = branch_opt else { continue };
            if !mask.iter().any(|&v| v) {
                continue;
            }
            let signed_num = self.signed_base(sigma);
            self.filter_guards(br, &signed_num, mask, &d_signs, line, m)?;
            let den_s = eval::eval_poly_signs(
                &br.den,
                self.index,
                &signed_num,
                &self.base_den,
                mask,
                &d_signs,
                line,
                m,
            )?;
            for (i, &s) in den_s.iter().enumerate() {
                if mask[i] && s != 0 {
                    defined[i] = true;
                }
            }
        }
        Ok(defined)
    }

    pub(super) fn to_radical(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<radical::Radical> {
        if self.index < 2 || !self.index.is_power_of_two() {
            return Err(CertError::UnsupportedOperator);
        }
        let (branch, mode) = match (&self.pos, &self.neg) {
            (Some(p), None) => (p, 1i8),
            (None, Some(n)) => (n, -1i8),
            (Some(p), Some(n)) if p == n => (p, 0i8),
            _ => return Err(CertError::UnsupportedOperator),
        };
        if let Some(z0) = &self.zero {
            let d0 = branch.den.first().cloned().unwrap_or_else(Q::zero);
            let n0 = branch.num.first().cloned().unwrap_or_else(Q::zero);
            if d0.is_zero() || n0.checked_div(&d0, m.bits())? != *z0 {
                return Err(CertError::UnsupportedOperator);
            }
        }
        let mut valid = self.valid.clone();
        if self.zero.is_none() {
            restrict(&mut valid, &line.signs(&self.base_num, m)?);
        }
        let g = radical::Radical::from_base_root(
            &self.base_num,
            &self.base_den,
            valid,
            self.index,
            mode,
            line,
            m,
        )?;
        g.eval_rational(&branch.num, &branch.den, &branch.guards, line, m)
    }

    pub(super) fn compare_values(
        a: &Value,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Vec<OrderingCell>>> {
        let Some(diff_sb) = align::try_binary(Op::Subtract, a, b, line, m)? else {
            return Ok(None);
        };
        let def_of = |v: &Value, m: &mut Meter<'_>| -> Result<Vec<bool>> {
            match v {
                Value::SameBase(sb) => sb.defined_mask(line, m),
                Value::Scalar(s) if s.form == Form::PLAIN => {
                    let mut valid = s.valid.clone();
                    restrict(&mut valid, &line.signs(&s.q, m)?);
                    Ok(valid)
                }
                Value::Radical(r) => Ok(r.scale.iter().map(|&s| s != 0).collect()),
                _ => Ok(v.signs(line, m)?.into_iter().map(|s| s.is_some()).collect()),
            }
        };
        let left_def = def_of(a, m)?;
        let right_def = def_of(b, m)?;
        let diff_signs = diff_sb.signs(line, m)?;
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let mut out = Vec::with_capacity(line.len());
        for i in 0..line.len() {
            let l = left_def[i];
            let r = right_def[i];
            let difference = if l && r {
                diff_signs[i].ok_or(CertError::CompletenessUnproved)?
            } else {
                0
            };
            out.push(OrderingCell {
                left: l,
                right: r,
                difference,
            });
        }
        Ok(Some(out))
    }
}

pub(super) fn rat_pow_signed(base: &Q, p: i64, m: &mut Meter<'_>) -> Result<Q> {
    let bits = m.bits();
    let exp = u32::try_from(p.unsigned_abs()).map_err(|_| CertError::BudgetExceeded("exponent"))?;
    let mag = base.checked_pow(exp, bits)?;
    if p < 0 {
        Q::one().checked_div(&mag, bits)
    } else {
        Ok(mag)
    }
}
