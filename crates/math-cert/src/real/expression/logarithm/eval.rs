//! Lazy sign/domain evaluation and commensurable `a^{c_0 + k*log_r(N/D)}`
//! collapse for `LogRat` in `math-cert`.
use super::super::exp::alg::{
    alg_binary, alg_defined_mask, alg_scale, const_alg, intersect_valid, is_algebraic,
    is_exp_operand, value_defined,
};
use super::super::{CertError, Meter, Op, Q, Result, Scalar, SignDomain, Value};
use super::poly::{MAX_LOG_MERGE_EXP, base_pow_checked, factor_log_poly, reduced_rat};
use super::rat::{ConstBaseKind, LogBase, LogRat, alg_int_pow, classify_const_base};
use malachite_base::num::arithmetic::traits::Gcd;

impl LogRat {
    /// Independently collapses `a^{c_0 + k*log_r(N/D)} = r^{(p_a/q_a) c_0} * (N/D)^{(p_a/q_a) k}`
    /// preserving `valid = base_mask & self.valid`.
    pub(in crate::real::expression) fn try_exp_collapse(
        &self,
        base_val: &Value,
        r_a: &Q,
        p_a: i64,
        q_a: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Value>> {
        let base_mask = alg_defined_mask(base_val, line, m)?;
        let valid = intersect_valid(&self.valid, &base_mask, m)?;
        let LogBase::Prim(r_l) = &self.base else {
            return Ok(None);
        };
        if r_l != r_a {
            return Ok(None);
        }
        let Some((k, c0)) = self.linear_parts() else {
            return Ok(None);
        };
        let scale_a = reduced_rat(p_a, i64::from(q_a), m.bits())?;
        let eff_k = k.checked_mul(&scale_a, m.bits())?;
        let eff_c = c0.checked_mul(&scale_a, m.bits())?;
        let (Ok((en, ed)), Ok((sn, sd))) = (eff_k.exponent(), eff_c.exponent()) else {
            return Ok(None);
        };
        let Some(lcm_d) = (u64::from(ed) / u64::from(ed.gcd(sd))).checked_mul(u64::from(sd)) else {
            return Ok(None);
        };
        let nested = !is_algebraic(&self.arg_num) || !is_algebraic(&self.arg_den);
        if (nested && (ed > 1 || sd > 1))
            || en.unsigned_abs() > MAX_LOG_MERGE_EXP as u64
            || ed > MAX_LOG_MERGE_EXP as u32
            || sn.unsigned_abs() > MAX_LOG_MERGE_EXP as u64
            || sd > 8
            || lcm_d > MAX_LOG_MERGE_EXP as u64
        {
            return Ok(None);
        }
        let Some(r_sn) = base_pow_checked(r_a, sn, m)? else {
            return Ok(None);
        };
        let coeff_val = if sd == 1 {
            const_alg(r_sn, line)
        } else {
            let exp_c = const_alg(reduced_rat(1, i64::from(sd), m.bits())?, line);
            Value::arithmetic(Op::Power, &[&const_alg(r_sn, line), &exp_c], line, m)?
        };
        let raw = if en == 0 {
            coeff_val
        } else {
            let u = alg_binary(Op::Divide, &self.arg_num, &self.arg_den, line, m)?;
            let exp_u = const_alg(eff_k, line);
            let u_pow = Value::arithmetic(Op::Power, &[&u, &exp_u], line, m)?;
            alg_binary(Op::Multiply, &coeff_val, &u_pow, line, m)?
        };
        let out = apply_valid_mask_alg(raw, &valid, m)?;
        Ok(Some(out))
    }

    fn root_level_compare_on(
        base: &LogBase,
        lhs: &Value,
        den_q: &Value,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<(
        Vec<super::super::OrderingCell>,
        Option<Vec<super::super::OrderingCell>>,
    )> {
        if p == 0 {
            let c = lhs.compare(den_q, line, m)?;
            let flip = match base {
                LogBase::Natural | LogBase::Prim(_) | LogBase::Surd(_) => None,
                LogBase::Alg(b) => Some(b.compare(&const_alg(Q::one(), line), line, m)?),
            };
            return Ok((c, flip));
        }
        match base {
            LogBase::Natural => Err(CertError::UnsupportedOperator),
            LogBase::Prim(r) => {
                let Some(c) = base_pow_checked(r, p, m)? else {
                    return Err(CertError::UnsupportedOperator);
                };
                let rhs = alg_scale(den_q, &c, line, m)?;
                Ok((lhs.compare(&rhs, line, m)?, None))
            }
            LogBase::Surd(qb) => Ok((
                super::laws::eval_surd_level_compare(qb, lhs, den_q, p, q, line, m)?,
                None,
            )),
            LogBase::Alg(base_val) => {
                if p.unsigned_abs() > MAX_LOG_MERGE_EXP as u64 {
                    return Err(CertError::UnsupportedOperator);
                }
                let bp = alg_int_pow(base_val, p.unsigned_abs() as u32, line, m)?;
                let c = if p > 0 {
                    let rhs = alg_binary(Op::Multiply, den_q, &bp, line, m)?;
                    lhs.compare(&rhs, line, m)?
                } else {
                    let l_scaled = alg_binary(Op::Multiply, lhs, &bp, line, m)?;
                    l_scaled.compare(den_q, line, m)?
                };
                let flip = base_val.compare(&const_alg(Q::one(), line), line, m)?;
                Ok((c, Some(flip)))
            }
        }
    }

    fn eval_root_sign_on(
        base: &LogBase,
        arg_num: &Value,
        arg_den: &Value,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let lhs = alg_int_pow(arg_num, q, line, m)?;
        let den_q = alg_int_pow(arg_den, q, line, m)?;
        let (cmp, base_flip) = Self::root_level_compare_on(base, &lhs, &den_q, p, q, line, m)?;
        m.pay(line.len(), line.len())?;
        Ok((0..line.len())
            .map(|i| {
                let c = cmp[i];
                if !c.left || !c.right {
                    return None;
                }
                let f = match &base_flip {
                    None => 1i8,
                    Some(bf) => {
                        if !bf[i].left || bf[i].difference == 0 {
                            return None;
                        }
                        bf[i].difference
                    }
                };
                Some(c.difference * f)
            })
            .collect())
    }

    pub(in crate::real::expression) fn eval_poly_on(
        base: &LogBase,
        arg_num: &Value,
        arg_den: &Value,
        poly: &[Q],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let Some((roots, rem_sign)) = factor_log_poly(poly, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        m.pay(line.len(), line.len().saturating_mul(2))?;
        let mut acc = vec![Some(rem_sign); line.len()];
        for ((p, q), mult) in roots {
            let rs = Self::eval_root_sign_on(base, arg_num, arg_den, p, q, line, m)?;
            let odd = mult % 2 == 1;
            for (slot, s) in acc.iter_mut().zip(rs) {
                *slot = match (*slot, s) {
                    (Some(_), Some(0)) => Some(0),
                    (Some(a), Some(b)) => Some(if odd { a * b } else { a }),
                    _ => None,
                };
            }
        }
        Ok(acc)
    }

    fn eval_poly_signs(
        &self,
        poly: &[Q],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        Self::eval_poly_on(&self.base, &self.arg_num, &self.arg_den, poly, line, m)
    }

    fn den_and_guards_signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<(Vec<bool>, Vec<i8>)> {
        let mut valid = self.valid.clone();
        let mut acc = vec![1i8; line.len()];
        if valid.iter().all(|v| !*v) {
            return Ok((valid, acc));
        }
        if self.den.is_empty() || self.guards.iter().any(Vec::is_empty) {
            valid.fill(false);
            return Ok((valid, acc));
        }
        for g in &self.guards {
            if g.len() > 1 {
                let gs = self.eval_poly_signs(g, line, m)?;
                for (v, s) in valid.iter_mut().zip(gs) {
                    if *v {
                        match s {
                            Some(0) => *v = false,
                            Some(_) => {}
                            None => return Err(CertError::CompletenessUnproved),
                        }
                    }
                }
            }
        }
        if self.den.len() > 1 {
            let ds = self.eval_poly_signs(&self.den, line, m)?;
            for ((v, a), s) in valid.iter_mut().zip(&mut acc).zip(ds) {
                if *v {
                    match s {
                        Some(0) => *v = false,
                        Some(x) => *a *= x,
                        None => return Err(CertError::CompletenessUnproved),
                    }
                }
            }
        } else if let Some(d0) = self.den.first() {
            let ds = d0.sign_i8();
            if ds == 0 {
                valid.fill(false);
            } else {
                for a in &mut acc {
                    *a *= ds;
                }
            }
        }
        Ok((valid, acc))
    }

    pub(in crate::real::expression) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        Ok(self.den_and_guards_signs(line, m)?.0)
    }

    pub(in crate::real::expression) fn eval_signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let (valid, acc) = self.den_and_guards_signs(line, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok(vec![None; line.len()]);
        }
        if self.num.is_empty() {
            return Ok(valid.into_iter().map(|ok| ok.then_some(0)).collect());
        }
        let ns = self.eval_poly_signs(&self.num, line, m)?;
        Ok(valid
            .into_iter()
            .zip(acc)
            .zip(ns)
            .map(|((ok, a), s)| if !ok { None } else { s.map(|x| a * x) })
            .collect())
    }
}

pub(super) fn apply_valid_mask_alg(val: Value, mask: &[bool], m: &mut Meter<'_>) -> Result<Value> {
    m.pay(mask.len(), 0)?;
    let apply = |dst: &mut [bool]| {
        for (v, &ok) in dst.iter_mut().zip(mask) {
            *v &= ok;
        }
    };
    Ok(match val {
        Value::Scalar(mut s) => {
            apply(&mut s.valid);
            Value::Scalar(s)
        }
        Value::SameBase(mut sb) => {
            apply(&mut sb.valid);
            Value::SameBase(sb)
        }
        Value::Radical(mut r) => {
            r.mask_all(mask);
            Value::Radical(r)
        }
        Value::Exp(mut e) => {
            apply(&mut e.valid);
            Value::Exp(e)
        }
        Value::Log(mut l) => {
            l.apply_mask(mask, m)?;
            Value::Log(l)
        }
        _ => return Err(CertError::UnsupportedOperator),
    })
}

pub(in crate::real::expression) fn try_const_base_power(
    base: &Value,
    exponent: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if !is_algebraic(base) {
        return Ok(None);
    }
    match classify_const_base(base, m)? {
        ConstBaseKind::Invalid => Err(CertError::UnsupportedOperator),
        ConstBaseKind::One => {
            if is_exp_operand(exponent) || matches!(exponent, Value::Log(_)) {
                let b_def = alg_defined_mask(base, line, m)?;
                let e_def = value_defined(exponent, line, m)?;
                let valid = intersect_valid(&b_def, &e_def, m)?;
                return Ok(Some(Value::Scalar(Scalar::checked(
                    vec![Q::one()],
                    vec![Q::one()],
                    valid,
                ))));
            }
            Ok(None)
        }
        ConstBaseKind::PrimPower(r, p, q) => {
            if let Value::Log(lg) = exponent
                && let super::Log::Rat(lr) = lg.as_ref()
                && let Some(res) = lr.try_exp_collapse(base, &r, p, q, line, m)?
            {
                return Ok(Some(res));
            }
            if !is_exp_operand(exponent) {
                return Ok(None);
            }
            let b_def = alg_defined_mask(base, line, m)?;
            let scale = reduced_rat(p, i64::from(q), m.bits())?;
            let scaled = alg_scale(exponent, &scale, line, m)?;
            let raw = super::super::exp::Exp::from_const_base(&r, &scaled, line, m)?;
            Ok(Some(apply_valid_mask_alg(raw, &b_def, m)?))
        }
        ConstBaseKind::Other => Ok(None),
    }
}
