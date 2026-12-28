//! Order of real products of logarithms. A factor can be cancelled for
//! comparison only after computing the original signs and definedness.
//! On a cell where both sides have the same nonzero sign s, compare
//! L/R with 1 and multiply by s.

use super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value, constant};

#[derive(Debug)]
pub(in crate::real) struct Log {
    scale: Q,
    upper: Vec<Value>,
    lower: Vec<Value>,
    signs: Vec<Option<i8>>,
}

pub(super) fn copy_algebraic(x: &Value, m: &mut Meter<'_>) -> Result<Value> {
    match x {
        Value::Scalar(s) => Ok(Value::Scalar(s.duplicate(m)?)),
        Value::SameBase(sb) => Ok(Value::SameBase(Box::new(sb.duplicate(m)?))),
        Value::Radical(r) => Ok(Value::Radical(Box::new(r.duplicate(m)?))),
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

/// For positive rationals, ln a / ln b is rational exactly when a
/// and b have the same primitive rational root up to reciprocation.
/// Extract exact roots of both coprime integers independently.
pub(super) fn primitive(q: &Q, m: &mut Meter<'_>) -> Result<(Q, i64)> {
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
            if a.form != super::Form::PLAIN
                || b.form != super::Form::PLAIN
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

fn reduce<'a>(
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

impl Log {
    pub(super) fn read(
        argument: &Value,
        base: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        m.pay(1, size_of::<Self>() + 2 * size_of::<Value>())?;
        let a = copy_algebraic(argument, m)?;
        let mut signs = factor_signs(&a, line, m)?;
        let mut lower = vec![];
        if let Some(d) = base {
            let d = copy_algebraic(d, m)?;
            for (s, r) in signs.iter_mut().zip(factor_signs(&d, line, m)?) {
                *s = s.zip(r.filter(|v| *v != 0)).map(|(x, y)| x * y);
            }
            lower.push(d);
        }
        Ok(Self {
            scale: Q::one(),
            upper: vec![a],
            lower,
            signs,
        })
    }

    fn from(x: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(
            line.len(),
            size_of::<Self>().saturating_add(line.len().saturating_mul(2)),
        )?;
        match x {
            Value::Scalar(s) => {
                let scale = s.constant(m)?;
                Ok(Self {
                    signs: vec![Some(scale.sign_i8()); line.len()],
                    scale,
                    upper: vec![],
                    lower: vec![],
                })
            }
            Value::Log(v) => {
                let copy = |xs: &[Value], m: &mut Meter<'_>| {
                    m.pay(xs.len(), xs.len().saturating_mul(size_of::<Value>()))?;
                    xs.iter()
                        .map(|x| copy_algebraic(x, m))
                        .collect::<Result<_>>()
                };
                Ok(Self {
                    scale: v.scale.clone(),
                    upper: copy(&v.upper, m)?,
                    lower: copy(&v.lower, m)?,
                    signs: v.signs.clone(),
                })
            }
            _ => Err(CertError::UnsupportedOperator),
        }
    }

    pub(super) fn product(
        op: Op,
        l: &Value,
        r: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut lhs = Self::from(l, line, m)?;
        let Some(r) = r else {
            lhs.scale = lhs.scale.neg();
            for s in lhs.signs.iter_mut().flatten() {
                *s = -*s;
            }
            return Ok(lhs);
        };
        let mut rhs = Self::from(r, line, m)?;
        let div = op == Op::Divide;
        lhs.scale = if div {
            std::mem::swap(&mut rhs.upper, &mut rhs.lower);
            lhs.scale.checked_div(&rhs.scale, m.bits())?
        } else {
            lhs.scale.checked_mul(&rhs.scale, m.bits())?
        };
        for (s, t) in lhs.signs.iter_mut().zip(rhs.signs) {
            *s = s.zip(t.filter(|v| !div || *v != 0)).map(|(x, y)| x * y);
        }
        m.pay(
            line.len(),
            (rhs.upper.len() + rhs.lower.len()).saturating_mul(size_of::<Value>()),
        )?;
        lhs.upper.extend(rhs.upper);
        lhs.lower.extend(rhs.lower);
        Ok(lhs)
    }

    pub(super) fn domain(&self) -> impl Iterator<Item = bool> + '_ {
        self.signs.iter().map(Option::is_some)
    }

    pub(super) fn signs(&self, m: &mut Meter<'_>) -> Result<Vec<Option<i8>>> {
        m.pay(self.signs.len(), 2 * self.signs.len())?;
        Ok(self.signs.clone())
    }

    /// The remaining ratio has the form (p/q) ln U / ln V. Its
    /// displacement from one has the sign of (U^p - V^q) ln V.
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
        let (k, pair) = reduce(u, v, k, m)?;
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

    pub(super) fn compare(
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let a = Self::from(l, line, m)?;
        let b = Self::from(r, line, m)?;
        m.pay(line.len(), line.len().saturating_mul(8))?;
        let mut delta = None;
        let mut out = Vec::with_capacity(line.len());
        for (i, (&x, &y)) in a.signs.iter().zip(&b.signs).enumerate() {
            let difference = match (x, y) {
                (Some(u), Some(v)) if u == v && u != 0 => {
                    if delta.is_none() {
                        delta = Some(a.delta(&b, line, m)?);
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
