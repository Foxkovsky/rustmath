//! Legacy multiplicative `LogProd` fallback and primitive rational root
//! decomposition in `math-cert`.
use super::super::exp::alg::{is_algebraic, plain_const_with_mask, strict_const};
use super::super::{
    CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value, constant,
};
use super::{Log, LogBase, LogRat};

pub(in crate::real::expression) type LogRatPair = (Q, Value, Value, Vec<bool>);

#[derive(Debug)]
pub(in crate::real) struct LogProd {
    scale: Q,
    upper: Vec<Value>,
    lower: Vec<Value>,
    signs: Vec<Option<i8>>,
}

pub(in crate::real::expression) fn copy_algebraic(x: &Value, m: &mut Meter<'_>) -> Result<Value> {
    match x {
        Value::Scalar(s) => Ok(Value::Scalar(s.duplicate(m)?)),
        Value::SameBase(sb) => Ok(Value::SameBase(Box::new(sb.duplicate(m)?))),
        Value::Radical(r) => Ok(Value::Radical(Box::new(r.duplicate(m)?))),
        Value::Exp(e) => Ok(Value::Exp(Box::new(e.duplicate(m)?))),
        Value::SurdExp(s) => Ok(Value::SurdExp(Box::new(s.duplicate(m)?))),
        Value::Log(l) => Ok(Value::Log(Box::new(l.duplicate(m)?))),
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn one(line: &dyn SignDomain) -> Value {
    Value::Scalar(Scalar::new(constant(Q::one()), line))
}

fn power(x: &Value, n: i64, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    let v = Value::Scalar(Scalar::new(constant(Q::from_pair(n, 1, m.bits())?), line));
    Value::arithmetic(Op::Power, &[x, &v], line, m)
}

fn factor_signs(x: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<Option<i8>>> {
    m.pay(line.len(), line.len().saturating_mul(4))?;
    let cmp = x.compare(&one(line), line, m)?;
    Ok(x.signs(line, m)?
        .into_iter()
        .zip(cmp)
        .map(|(s, c)| (s == Some(1) && c.left).then_some(c.difference))
        .collect())
}

/// For positive rationals, ln a / ln b is rational iff a and b share the same
/// primitive rational root up to reciprocation.
pub(in crate::real::expression) fn primitive(q: &Q, m: &mut Meter<'_>) -> Result<(Q, i64)> {
    let reverse = q.cmp_exact(&Q::one()).is_lt();
    let mut x = if reverse {
        Q::one().checked_div(q, m.bits())?
    } else {
        q.clone()
    };
    let mut exp = if reverse { -1i64 } else { 1 };
    let mut k = 2u32;
    while u64::from(k) < x.width() {
        let w = usize::try_from(x.width()).map_err(|_| CertError::BudgetExceeded("bits"))?;
        m.pay(w, w.saturating_mul(2))?;
        if let Some(y) = x.root_magnitude(k) {
            exp = exp
                .checked_mul(i64::from(k))
                .ok_or(CertError::BudgetExceeded("exponent"))?;
            x = y;
        } else {
            k = k
                .checked_add(1)
                .ok_or(CertError::BudgetExceeded("exponent"))?;
        }
    }
    Ok((x, exp))
}

fn ratio(x: &Value, y: &Value, m: &mut Meter<'_>) -> Result<Option<Q>> {
    match (x, y) {
        (Value::Scalar(a), Value::Scalar(b)) => {
            if a.form == b.form && m.product(&a.p, &b.q)? == m.product(&a.q, &b.p)? {
                return Ok(Some(Q::one()));
            }
            if a.form != super::super::Form::PLAIN
                || b.form != super::super::Form::PLAIN
                || a.p.len() > 1
                || b.p.len() > 1
                || a.q.len() != 1
                || b.q.len() != 1
                || !a.valid.iter().chain(&b.valid).all(|v| *v)
            {
                return Ok(None);
            }
            let (l, r) = (a.constant(m)?, b.constant(m)?);
            if l.sign_i8() != 1 || r.sign_i8() != 1 || l == Q::one() || r == Q::one() {
                return Ok(None);
            }
            let (u, p) = primitive(&l, m)?;
            let (v, q) = primitive(&r, m)?;
            if u != v {
                return Ok(None);
            }
            let a = Q::from_pair(p, 1, m.bits())?;
            let d = Q::from_pair(q, 1, m.bits())?;
            Ok(Some(a.checked_div(&d, m.bits())?))
        }
        (Value::SameBase(a), Value::SameBase(b)) if a == b => Ok(Some(Q::one())),
        (Value::Radical(a), Value::Radical(b)) if a == b => Ok(Some(Q::one())),
        _ => Ok(None),
    }
}

fn reduce_prod<'a>(
    mut num: Vec<&'a Value>,
    mut den: Vec<&'a Value>,
    mut scale: Q,
    m: &mut Meter<'_>,
) -> Result<(Q, Option<(&'a Value, &'a Value)>)> {
    if num.len() != den.len() {
        return Err(CertError::UnsupportedOperator);
    }
    let mut i = 0;
    while num.len() > 1 {
        let a = num.get(i).ok_or(CertError::UnsupportedOperator)?;
        let mut matched = None;
        for (index, d) in den.iter().enumerate() {
            m.pay(1, 0)?;
            if let Some(q) = ratio(a, d, m)? {
                scale = scale.checked_mul(&q, m.bits())?;
                matched = Some(index);
                break;
            }
        }
        if let Some(j) = matched {
            num.remove(i);
            den.remove(j);
        } else {
            i += 1;
        }
    }
    Ok((scale, num.pop().zip(den.pop())))
}

impl LogProd {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        let copy = |xs: &[Value], m: &mut Meter<'_>| {
            m.pay(xs.len(), xs.len().saturating_mul(size_of::<Value>()))?;
            xs.iter()
                .map(|x| copy_algebraic(x, m))
                .collect::<Result<_>>()
        };
        m.pay(self.signs.len(), self.signs.len())?;
        Ok(Self {
            scale: self.scale.clone(),
            upper: copy(&self.upper, m)?,
            lower: copy(&self.lower, m)?,
            signs: self.signs.clone(),
        })
    }

    pub(super) fn negate(mut self) -> Self {
        self.scale = self.scale.neg();
        for s in self.signs.iter_mut().flatten() {
            *s = -*s;
        }
        self
    }

    pub(super) fn apply_mask(&mut self, mask: &[bool]) {
        for (s, &ok) in self.signs.iter_mut().zip(mask) {
            if !ok {
                *s = None;
            }
        }
    }

    pub(super) fn domain(&self) -> Vec<bool> {
        self.signs.iter().map(Option::is_some).collect()
    }

    pub(in crate::real::expression) fn try_as_log_rat_pair(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<LogRatPair>> {
        if self.upper.len() != 2 || self.lower.len() > 2 {
            return Ok(None);
        }
        let Ok(r0) = LogRat::read_value(&self.upper[0], self.lower.first(), line, m) else {
            return Ok(None);
        };
        let Ok(r1) = LogRat::read_value(&self.upper[1], self.lower.get(1), line, m) else {
            return Ok(None);
        };
        if matches!(&r0, Value::Log(l) if matches!(l.as_ref(), Log::Rat(_)))
            && matches!(&r1, Value::Log(l) if matches!(l.as_ref(), Log::Rat(_)))
        {
            Ok(Some((self.scale.clone(), r0, r1, self.domain())))
        } else {
            Ok(None)
        }
    }

    pub(in crate::real::expression) fn try_as_log_rat_quotient(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(Value, LogRat, Vec<bool>)>> {
        let pair = match (self.upper.as_slice(), self.lower.as_slice()) {
            ([u], [v]) => Some(((u, None), (v, None))),
            ([u0, u1], [v0, v1]) => {
                let c = |x: &Value, m: &mut Meter<'_>| strict_const(x, m).map(|o| o.is_some());
                if c(v0, m)? && c(u1, m)? {
                    Some(((u0, Some(v0)), (v1, Some(u1))))
                } else if c(v1, m)? && c(u0, m)? {
                    Some(((u1, Some(v1)), (v0, Some(u0))))
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(((ua, ub), (va, vb))) = pair else {
            return Ok(None);
        };
        let (Ok(num_v), Ok(den_v)) = (
            LogRat::read_value(ua, ub, line, m),
            LogRat::read_value(va, vb, line, m),
        ) else {
            return Ok(None);
        };
        let Value::Log(dl) = den_v else {
            return Ok(None);
        };
        let Log::Rat(den_lr) = *dl else {
            return Ok(None);
        };
        if !matches!(&num_v, Value::Log(l) if matches!(l.as_ref(), Log::Rat(_))) {
            return Ok(None);
        }
        let scaled = Log::binary(
            Op::Multiply,
            &Value::Scalar(Scalar::new(constant(self.scale.clone()), line)),
            Some(&num_v),
            line,
            m,
        )?;
        Ok(Some((scaled, den_lr, self.domain())))
    }

    pub(super) fn signs(&self, m: &mut Meter<'_>) -> Result<Vec<Option<i8>>> {
        m.pay(self.signs.len(), 2 * self.signs.len())?;
        Ok(self.signs.clone())
    }

    pub(super) fn can_lift(v: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<bool> {
        match v {
            Value::Log(l) => match l.as_ref() {
                Log::Prod(_) => Ok(true),
                Log::Rat(r) => Ok(is_algebraic(&r.arg_num)
                    && is_algebraic(&r.arg_den)
                    && !matches!(&r.base, LogBase::Surd(_))
                    && !matches!(&r.base, LogBase::Alg(x) if !is_algebraic(x))
                    && strict_const(&r.arg_den, m)?.is_some_and(|q| q == Q::one())),
            },
            _ => Ok(plain_const_with_mask(v, line, m)?.is_some()),
        }
    }

    fn from_rat(r: &LogRat, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Option<Self>> {
        if !is_algebraic(&r.arg_num)
            || !is_algebraic(&r.arg_den)
            || matches!(&r.base, LogBase::Surd(_))
            || matches!(&r.base, LogBase::Alg(x) if !is_algebraic(x))
            || !strict_const(&r.arg_den, m)?.is_some_and(|q| q == Q::one())
        {
            return Ok(None);
        }
        let base_val = match &r.base {
            LogBase::Natural | LogBase::Surd(_) => None,
            LogBase::Prim(q) => Some(Value::Scalar(Scalar::new(constant(q.clone()), line))),
            LogBase::Alg(x) => Some(copy_algebraic(x, m)?),
        };
        if r.den.len() == 1
            && r.den[0] == Q::one()
            && r.guards.is_empty()
            && r.num.len() == 2
            && r.num[0].is_zero()
        {
            return Ok(Some(Self {
                scale: r.num[1].clone(),
                upper: vec![copy_algebraic(&r.arg_num, m)?],
                lower: base_val.into_iter().collect(),
                signs: r.eval_signs(line, m)?,
            }));
        }
        if r.num.len() == 1 && r.den.len() == 2 && r.den[0].is_zero() && r.guards.len() <= 1 {
            return Ok(Some(Self {
                scale: r.num[0].checked_div(&r.den[1], m.bits())?,
                upper: base_val.into_iter().collect(),
                lower: vec![copy_algebraic(&r.arg_num, m)?],
                signs: r.eval_signs(line, m)?,
            }));
        }
        if r.num.is_empty() && r.den.len() == 1 && r.guards.is_empty() {
            return Ok(Some(Self {
                scale: Q::zero(),
                upper: vec![],
                lower: vec![],
                signs: r.valid.iter().map(|&ok| ok.then_some(0)).collect(),
            }));
        }
        Ok(None)
    }

    pub(super) fn from_value(
        x: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        m.pay(
            line.len(),
            size_of::<Self>().saturating_add(line.len().saturating_mul(2)),
        )?;
        match x {
            Value::Scalar(_) => {
                let Some((scale, mask)) = plain_const_with_mask(x, line, m)? else {
                    return Ok(None);
                };
                let sg = scale.sign_i8();
                Ok(Some(Self {
                    signs: mask.into_iter().map(|ok| ok.then_some(sg)).collect(),
                    scale,
                    upper: vec![],
                    lower: vec![],
                }))
            }
            Value::Log(v) => match v.as_ref() {
                Log::Prod(p) => p.duplicate(m).map(Some),
                Log::Rat(r) => Self::from_rat(r, line, m),
            },
            _ => Ok(None),
        }
    }

    pub(super) fn combine(
        mut self,
        mut rhs: Self,
        div: bool,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        self.scale = if div {
            std::mem::swap(&mut rhs.upper, &mut rhs.lower);
            self.scale.checked_div(&rhs.scale, m.bits())?
        } else {
            self.scale.checked_mul(&rhs.scale, m.bits())?
        };
        for (s, t) in self.signs.iter_mut().zip(rhs.signs) {
            *s = s.zip(t.filter(|v| !div || *v != 0)).map(|(x, y)| x * y);
        }
        m.pay(
            line.len(),
            (rhs.upper.len() + rhs.lower.len()).saturating_mul(size_of::<Value>()),
        )?;
        self.upper.extend(rhs.upper);
        self.lower.extend(rhs.lower);
        Ok(self)
    }

    fn delta(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let n = self.upper.len() + self.lower.len() + other.upper.len() + other.lower.len();
        m.pay(n, n.saturating_mul(size_of::<&Value>()))?;
        let u = self.upper.iter().chain(&other.lower).collect();
        let v = self.lower.iter().chain(&other.upper).collect();
        let k = self.scale.checked_div(&other.scale, m.bits())?;
        let (k, pair) = reduce_prod(u, v, k, m)?;
        let Some((x, y)) = pair else {
            let s = k.checked_sub(&Q::one(), m.bits())?.sign_i8();
            return Ok(vec![Some(s); line.len()]);
        };
        let (p, q) = k.exponent()?;
        let l = power(x, p.abs(), line, m)?;
        let r = power(y, i64::from(q), line, m)?;
        let cmp = if p > 0 {
            l.compare(&r, line, m)?
        } else {
            let product = Value::arithmetic(Op::Multiply, &[&l, &r], line, m)?;
            one(line).compare(&product, line, m)?
        };
        Ok(factor_signs(y, line, m)?
            .into_iter()
            .zip(cmp)
            .map(|(s, c)| s.filter(|_| c.left && c.right).map(|v| v * c.difference))
            .collect())
    }

    pub(super) fn compare_two(
        a: &Self,
        b: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        m.pay(line.len(), line.len().saturating_mul(8))?;
        let mut delta = None;
        let mut out = Vec::with_capacity(line.len());
        for (i, (&x, &y)) in a.signs.iter().zip(&b.signs).enumerate() {
            let difference = match (x, y) {
                (Some(u), Some(v)) if u == v && u != 0 => {
                    if delta.is_none() {
                        delta = Some(a.delta(b, line, m)?);
                    }
                    u * delta
                        .as_ref()
                        .and_then(|d| d[i])
                        .ok_or(CertError::ProblemConclusionMismatch)?
                }
                (Some(u), Some(v)) => (u - v).signum(),
                _ => 0,
            };
            out.push(OrderingCell {
                left: x.is_some(),
                right: y.is_some(),
                difference,
            });
        }
        Ok(out)
    }
}
