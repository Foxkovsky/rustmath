//! Independent checked replay core for `LogRat`: base canonicalization,
//! normalization, and integer powers in `math-cert`.
use super::super::super::arithmetic::{P, constant, reduce};
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_defined_mask, alg_scale, const_alg, copy_alg,
    intersect_valid, is_log_operand,
};
use super::super::exp::factored_add::scalar_const_power;
use super::super::exp::poly::{exact_log_int, poly_deg, primitive_base};
use super::super::{CertError, Meter, Op, Q, Result, Scalar, SignDomain, Value};
use super::poly::{MAX_LOG_DEG, poly_bits_ok, push_guard, reduced_rat, subst_affine};
use malachite_base::num::arithmetic::traits::Gcd;

#[derive(Debug)]
pub(in crate::real::expression) enum LogBase {
    Natural,
    Prim(Q),
    Alg(Box<Value>),
}

impl LogBase {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        match self {
            Self::Natural => Ok(Self::Natural),
            Self::Prim(r) => Ok(Self::Prim(r.clone())),
            Self::Alg(x) => Ok(Self::Alg(Box::new(copy_alg(x, m)?))),
        }
    }

    pub(in crate::real::expression) fn same(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        match (self, other) {
            (Self::Natural, Self::Natural) => Ok(true),
            (Self::Prim(a), Self::Prim(d)) => Ok(a == d),
            (Self::Alg(a), Self::Alg(d)) => {
                let Ok(diff) = alg_binary(Op::Subtract, a, d, line, m) else {
                    return Ok(false);
                };
                Ok(alg_constant_value(&diff, line, m)?.is_some_and(|c| c.is_zero()))
            }
            _ => Ok(false),
        }
    }
}

#[derive(Debug)]
pub(in crate::real) struct LogRat {
    pub(in crate::real::expression) base: LogBase,
    pub(in crate::real::expression) arg_num: Box<Value>,
    pub(in crate::real::expression) arg_den: Box<Value>,
    pub(in crate::real::expression) num: P,
    pub(in crate::real::expression) den: P,
    pub(in crate::real::expression) guards: Vec<P>,
    pub(in crate::real::expression) valid: Vec<bool>,
}

pub(in crate::real::expression) enum ConstBaseKind {
    Invalid,
    One,
    PrimPower(Q, i64, u32),
    Other,
}

pub(in crate::real::expression) fn classify_const_base(
    v: &Value,
    m: &mut Meter<'_>,
) -> Result<ConstBaseKind> {
    let Some((sign, rad, num, den)) = scalar_const_power(v, m)? else {
        return Ok(ConstBaseKind::Other);
    };
    if sign <= 0 {
        return Ok(ConstBaseKind::Invalid);
    }
    if rad == Q::one() || num == 0 {
        return Ok(ConstBaseKind::One);
    }
    let Some((prim, k)) = primitive_base(&rad, m)? else {
        return Ok(ConstBaseKind::Other);
    };
    let Some(p) = k.checked_mul(i64::from(num)) else {
        return Ok(ConstBaseKind::Other);
    };
    let g = p.unsigned_abs().gcd(u64::from(den));
    let g_i64 = i64::try_from(g).unwrap_or(1);
    let g_u32 = u32::try_from(g).unwrap_or(1);
    Ok(ConstBaseKind::PrimPower(prim, p / g_i64, den / g_u32))
}

pub(super) fn alg_int_pow(
    v: &Value,
    exp: u32,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if exp == 0 {
        return Ok(const_alg(Q::one(), line));
    }
    if exp == 1 {
        return copy_alg(v, m);
    }
    let e = const_alg(Q::from_pair(i64::from(exp), 1, m.bits())?, line);
    Value::arithmetic(Op::Power, &[v, &e], line, m)
}

fn positive_mask(v: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<bool>> {
    m.pay(line.len(), line.len())?;
    Ok(v.signs(line, m)?
        .into_iter()
        .map(|s| s == Some(1))
        .collect())
}

fn base_valid_mask(v: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<bool>> {
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let pos = positive_mask(v, line, m)?;
    let cmp = v.compare(&const_alg(Q::one(), line), line, m)?;
    Ok(pos
        .into_iter()
        .zip(cmp)
        .map(|(p, c)| p && c.left && c.difference != 0)
        .collect())
}

impl LogRat {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        Scalar::charge_copy(&self.num, m)?;
        Scalar::charge_copy(&self.den, m)?;
        for g in &self.guards {
            Scalar::charge_copy(g, m)?;
        }
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        Ok(Self {
            base: self.base.duplicate(m)?,
            arg_num: Box::new(copy_alg(&self.arg_num, m)?),
            arg_den: Box::new(copy_alg(&self.arg_den, m)?),
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            valid: self.valid.clone(),
        })
    }

    pub(super) fn invalid_atom(line: &dyn SignDomain) -> Self {
        Self {
            base: LogBase::Natural,
            arg_num: Box::new(const_alg(Q::one(), line)),
            arg_den: Box::new(const_alg(Q::one(), line)),
            num: vec![],
            den: vec![Q::one()],
            guards: Vec::new(),
            valid: vec![false; line.len()],
        }
    }

    pub(super) fn read_value(
        arg: &Value,
        base: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if !is_log_operand(arg) || base.is_some_and(|x| !is_log_operand(x)) {
            return Err(CertError::UnsupportedOperator);
        }
        let mut valid = positive_mask(arg, line, m)?;
        let arg_def = alg_defined_mask(arg, line, m)?;
        valid = intersect_valid(&valid, &arg_def, m)?;
        let Some(base_val) = base else {
            if matches!(classify_const_base(arg, m)?, ConstBaseKind::One) {
                return Ok(Value::Scalar(Scalar::checked(
                    vec![],
                    vec![Q::one()],
                    valid,
                )));
            }
            return Ok(Value::Log(Box::new(super::Log::Rat(Self {
                base: LogBase::Natural,
                arg_num: Box::new(copy_alg(arg, m)?),
                arg_den: Box::new(const_alg(Q::one(), line)),
                num: vec![Q::zero(), Q::one()],
                den: vec![Q::one()],
                guards: Vec::new(),
                valid,
            }))));
        };
        let b_ok = base_valid_mask(base_val, line, m)?;
        let b_def = alg_defined_mask(base_val, line, m)?;
        valid = intersect_valid(&valid, &b_ok, m)?;
        valid = intersect_valid(&valid, &b_def, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok(Value::Log(Box::new(super::Log::Rat(Self::invalid_atom(
                line,
            )))));
        }
        let base_kind = classify_const_base(base_val, m)?;
        let arg_kind = classify_const_base(arg, m)?;
        Self::read_with_base(arg, base_val, &base_kind, &arg_kind, valid, line, m)
    }

    fn atom(
        base: LogBase,
        arg_num: Value,
        num: P,
        den: P,
        guards: Vec<P>,
        valid: Vec<bool>,
        line: &dyn SignDomain,
    ) -> Value {
        Value::Log(Box::new(super::Log::Rat(Self {
            base,
            arg_num: Box::new(arg_num),
            arg_den: Box::new(const_alg(Q::one(), line)),
            num,
            den,
            guards,
            valid,
        })))
    }

    fn read_prim_base(
        arg: &Value,
        r: &Q,
        pb: i64,
        qb: u32,
        valid: Vec<bool>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if let Some(res) = try_collapse_exp_arg(arg, r, pb, qb, &valid, line, m)? {
            return Ok(res);
        }
        let slope = reduced_rat(i64::from(qb), pb, m.bits())?;
        Ok(Self::atom(
            LogBase::Prim(r.clone()),
            copy_alg(arg, m)?,
            vec![Q::zero(), slope],
            vec![Q::one()],
            Vec::new(),
            valid,
            line,
        ))
    }

    fn read_with_base(
        arg: &Value,
        base_val: &Value,
        base_kind: &ConstBaseKind,
        arg_kind: &ConstBaseKind,
        valid: Vec<bool>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        use ConstBaseKind::{Invalid, One, Other, PrimPower};
        let scalar = |num: P| {
            Ok(Value::Scalar(Scalar::checked(
                num,
                vec![Q::one()],
                valid.clone(),
            )))
        };
        if matches!(base_kind, Other)
            && let Ok(diff) = alg_binary(Op::Subtract, arg, base_val, line, m)
            && alg_constant_value(&diff, line, m)?.is_some_and(|c| c.is_zero())
        {
            return scalar(vec![Q::one()]);
        }
        let (one, t) = (vec![Q::one()], vec![Q::zero(), Q::one()]);
        match (base_kind, arg_kind) {
            (Invalid | One, _) | (_, Invalid) => Ok(Value::Log(Box::new(super::Log::Rat(
                Self::invalid_atom(line),
            )))),
            (PrimPower(..) | Other, One) => scalar(vec![]),
            (PrimPower(rb, pb, qb), PrimPower(ru, pu, qu)) if rb == ru => {
                let n = pu
                    .checked_mul(i64::from(*qb))
                    .ok_or(CertError::UnsupportedOperator)?;
                let d = pb
                    .checked_mul(i64::from(*qu))
                    .ok_or(CertError::UnsupportedOperator)?;
                scalar(constant(reduced_rat(n, d, m.bits())?))
            }
            (PrimPower(r, pb, qb), _) => Self::read_prim_base(arg, r, *pb, *qb, valid, line, m),
            (Other, PrimPower(r, pu, qu)) => {
                let num = constant(reduced_rat(*pu, i64::from(*qu), m.bits())?);
                Ok(Self::atom(
                    LogBase::Prim(r.clone()),
                    copy_alg(base_val, m)?,
                    num,
                    t.clone(),
                    vec![t],
                    valid,
                    line,
                ))
            }
            (Other, Other) => {
                if let Some(res) =
                    super::reduce_var::try_reduce_var_base_log(arg, base_val, &valid, line, m)?
                {
                    return Ok(res);
                }
                let base = LogBase::Alg(Box::new(copy_alg(base_val, m)?));
                Ok(Self::atom(
                    base,
                    copy_alg(arg, m)?,
                    t,
                    one,
                    vec![],
                    valid,
                    line,
                ))
            }
        }
    }

    pub(super) fn constant_like(&self, c: Q, valid: Vec<bool>, m: &mut Meter<'_>) -> Result<Self> {
        Ok(Self {
            base: self.base.duplicate(m)?,
            arg_num: Box::new(copy_alg(&self.arg_num, m)?),
            arg_den: Box::new(copy_alg(&self.arg_den, m)?),
            num: constant(c),
            den: vec![Q::one()],
            guards: Vec::new(),
            valid,
        })
    }

    pub(super) fn normalize(mut self, m: &mut Meter<'_>) -> Result<Self> {
        if self.den.is_empty() || self.guards.iter().any(Vec::is_empty) {
            self.valid.fill(false);
            return Ok(self);
        }
        if self.num.is_empty() {
            if !push_guard(&mut self.guards, &self.den, m)? {
                self.valid.fill(false);
            }
            self.den = vec![Q::one()];
            return Ok(self);
        }
        let g = m.gcd(self.num.clone(), self.den.clone())?;
        if g.len() > 1 && !push_guard(&mut self.guards, &g, m)? {
            self.valid.fill(false);
            return Ok(self);
        }
        let (num, den) = reduce(&self.num, &self.den, m)?;
        self.num = num;
        self.den = den;
        if !poly_bits_ok(&self.num) || !poly_bits_ok(&self.den) {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(self)
    }

    pub(super) fn negate(mut self) -> Self {
        for c in &mut self.num {
            *c = c.neg();
        }
        self
    }

    pub(super) fn int_power(mut self, k: i64, m: &mut Meter<'_>) -> Result<Self> {
        if self.valid.iter().all(|v| !*v) {
            return Ok(self);
        }
        if k == 0 {
            if self.num.is_empty()
                || !push_guard(&mut self.guards, &self.num, m)?
                || !push_guard(&mut self.guards, &self.den, m)?
            {
                self.valid.fill(false);
                return Ok(self);
            }
            self.num = vec![Q::one()];
            self.den = vec![Q::one()];
            return Ok(self);
        }
        let mag = u32::try_from(k.unsigned_abs()).map_err(|_| CertError::UnsupportedOperator)?;
        let max_d = poly_deg(&self.num).max(poly_deg(&self.den));
        if max_d.saturating_mul(mag as usize) > MAX_LOG_DEG {
            return Err(CertError::UnsupportedOperator);
        }
        if k < 0 {
            if self.num.is_empty()
                || !push_guard(&mut self.guards, &self.num, m)?
                || !push_guard(&mut self.guards, &self.den, m)?
            {
                self.valid.fill(false);
                return Ok(self);
            }
            std::mem::swap(&mut self.num, &mut self.den);
        }
        self.num = m.power(&self.num, mag)?;
        self.den = m.power(&self.den, mag)?;
        self.normalize(m)
    }

    pub(super) fn linear_parts(&self) -> Option<(Q, Q)> {
        if self.den.len() == 1
            && self.den[0] == Q::one()
            && self.guards.is_empty()
            && self.num.len() <= 2
        {
            let c0 = self.num.first().cloned().unwrap_or_else(Q::zero);
            let c1 = self.num.get(1).cloned().unwrap_or_else(Q::zero);
            Some((c1, c0))
        } else {
            None
        }
    }

    pub(super) fn apply_affine_subst(
        &mut self,
        p: i64,
        k: i64,
        q: u32,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        let Some(num) = subst_affine(&self.num, p, k, q, m)? else {
            return Ok(false);
        };
        let Some(den) = subst_affine(&self.den, p, k, q, m)? else {
            return Ok(false);
        };
        let mut guards = Vec::with_capacity(self.guards.len());
        for g in &self.guards {
            let Some(sg) = subst_affine(g, p, k, q, m)? else {
                return Ok(false);
            };
            if !push_guard(&mut guards, &sg, m)? {
                return Ok(false);
            }
        }
        let Some(lead) = den.last().cloned().filter(|c| !c.is_zero()) else {
            return Ok(false);
        };
        let inv = Q::one().checked_div(&lead, m.bits())?;
        let num_s = crate::poly_q::poly_scale(&inv, &num, m.bits())?;
        let den_s = crate::poly_q::poly_scale(&inv, &den, m.bits())?;
        if !super::poly::poly_bits_ok(&num_s) || !super::poly::poly_bits_ok(&den_s) {
            return Ok(false);
        }
        self.num = num_s;
        self.den = den_s;
        self.guards = guards;
        Ok(true)
    }
}

fn try_collapse_exp_arg(
    arg: &Value,
    rb: &Q,
    pb: i64,
    qb: u32,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Value::Exp(e) = arg else {
        return Ok(None);
    };
    if !e.is_monomial() || e.num.is_empty() || e.den.is_empty() {
        return Ok(None);
    }
    let bits = m.bits();
    let c = e.num[0].checked_div(&e.den[0], bits)?;
    if c.sign_i8() <= 0 {
        return Ok(None);
    }
    let Some(m_c) = exact_log_int(&c, rb, m)? else {
        return Ok(None);
    };
    let scale = reduced_rat(i64::from(qb), pb, bits)?;
    let raw = if e.scale_base == Q::one() {
        let mc = Q::from_pair(m_c, 1, bits)?;
        const_alg(mc.checked_mul(&scale, bits)?, line)
    } else {
        let Some(m_s) = exact_log_int(&e.scale_base, rb, m)? else {
            return Ok(None);
        };
        let ms = Q::from_pair(m_s, 1, bits)?;
        let term = alg_scale(&e.scale_exp, &ms, line, m)?;
        let shifted = if m_c == 0 {
            term
        } else {
            let mc = Q::from_pair(m_c, 1, bits)?;
            alg_binary(Op::Add, &term, &const_alg(mc, line), line, m)?
        };
        alg_scale(&shifted, &scale, line, m)?
    };
    Ok(Some(super::eval::apply_valid_mask_alg(raw, valid, m)?))
}
