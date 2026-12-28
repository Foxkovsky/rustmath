//! Independent replay for real logarithmic products `alg(x) * scale * prod ln(u_i) / prod ln(v_j)`
//! and commensurate-base linear combination folding (preserving all input domain masks).
use super::super::{CertError, Form, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};
use super::LogKind;
use super::align::{
    MAX_DEGREE, copy_algebraic, factor_signs, one, plain_constant_raw, power_val, ratio,
    same_algebraic, value_valid_mask,
};
use super::rational::LogRational;
use crate::poly_q;

#[derive(Debug)]
pub(super) struct LogProduct {
    pub(super) scale: Q,
    pub(super) alg: Option<Value>,
    pub(super) upper: Vec<Value>,
    pub(super) lower: Vec<Value>,
    pub(super) signs: Vec<Option<i8>>,
}

pub(super) struct LinearTerm {
    pub(super) scale: Q,
    pub(super) base: Option<Value>,
    pub(super) arg: Value,
    pub(super) shift: Q,
    pub(super) valid: Vec<bool>,
}

fn copy_vec(xs: &[Value], m: &mut Meter<'_>) -> Result<Vec<Value>> {
    m.pay(xs.len(), xs.len().saturating_mul(size_of::<Value>()))?;
    xs.iter().map(|x| copy_algebraic(x, m)).collect()
}

fn proportional_alg(a: Option<&Value>, d: Option<&Value>, m: &mut Meter<'_>) -> Result<Option<Q>> {
    match (a, d) {
        (None, None) => Ok(Some(Q::one())),
        (Some(x), Some(y)) => {
            if same_algebraic(x, y, m)? {
                return Ok(Some(Q::one()));
            }
            let (Value::Scalar(sx), Value::Scalar(sy)) = (x, y) else {
                return Ok(None);
            };
            if sx.form != Form::PLAIN || sy.form != Form::PLAIN {
                return Ok(None);
            }
            let lhs = m.product(&sx.p, &sy.q)?;
            let rhs = m.product(&sy.p, &sx.q)?;
            if lhs.is_empty() || lhs.len() != rhs.len() {
                return Ok(None);
            }
            let (Some(la), Some(ld)) = (lhs.last(), rhs.last()) else {
                return Ok(None);
            };
            let k = la.checked_div(ld, m.bits())?;
            Ok((lhs == poly_q::poly_scale(&k, &rhs, m.bits())?).then_some(k))
        }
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

/// Sign of `scale * ln(x) / ln(y) - 1`, preserving all factor domains.
pub(super) fn ratio_minus_one(
    x: &Value,
    y: &Value,
    scale: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
    let (p, q) = scale.exponent()?;
    let l = power_val(x, p.abs(), line, m)?;
    let r = power_val(y, i64::from(q), line, m)?;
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

impl LogProduct {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(
            self.signs.len(),
            size_of::<Self>().saturating_add(self.signs.len().saturating_mul(2)),
        )?;
        Ok(Self {
            scale: self.scale.clone(),
            alg: self
                .alg
                .as_ref()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            upper: copy_vec(&self.upper, m)?,
            lower: copy_vec(&self.lower, m)?,
            signs: self.signs.clone(),
        })
    }

    pub(super) fn restrict_valid(&mut self, mask: &[bool]) {
        for (slot, &ok) in self.signs.iter_mut().zip(mask) {
            if !ok {
                *slot = None;
            }
        }
    }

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
            alg: None,
            upper: vec![a],
            lower,
            signs,
        })
    }

    fn from_value(x: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Option<Self>> {
        m.pay(
            line.len(),
            size_of::<Self>().saturating_add(line.len().saturating_mul(2)),
        )?;
        match x {
            Value::Log(v) => match &v.0 {
                LogKind::Product(p) => p.duplicate(m).map(Some),
                _ => Ok(None),
            },
            other => {
                if let Some(scale) = plain_constant_raw(other, m)? {
                    let mask = value_valid_mask(other, line, m)?;
                    let s = scale.sign_i8();
                    return Ok(Some(Self {
                        scale,
                        alg: None,
                        upper: vec![],
                        lower: vec![],
                        signs: mask.into_iter().map(|ok| ok.then_some(s)).collect(),
                    }));
                }
                let Ok(alg) = copy_algebraic(other, m) else {
                    return Ok(None);
                };
                let signs = alg.signs(line, m)?;
                Ok(Some(Self {
                    scale: Q::one(),
                    alg: Some(alg),
                    upper: vec![],
                    lower: vec![],
                    signs,
                }))
            }
        }
    }

    pub(super) fn try_binary(
        op: Op,
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let (Some(mut lhs), Some(mut rhs)) =
            (Self::from_value(l, line, m)?, Self::from_value(r, line, m)?)
        else {
            return Ok(None);
        };
        let div = op == Op::Divide;
        if div && rhs.scale.is_zero() {
            return Err(CertError::UnsupportedOperator);
        }
        lhs.alg = match (lhs.alg.take(), rhs.alg.take()) {
            (None, None) => None,
            (Some(x), None) => Some(x),
            (None, Some(y)) if !div => Some(y),
            (None, Some(y)) => Some(Value::arithmetic(Op::Divide, &[&one(line), &y], line, m)?),
            (Some(x), Some(y)) => Some(Value::arithmetic(op, &[&x, &y], line, m)?),
        };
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
        Ok(Some(lhs))
    }

    pub(super) fn as_linear_term(&self, m: &mut Meter<'_>) -> Result<Option<LinearTerm>> {
        if self.alg.is_some() || self.upper.len() != 1 || self.lower.len() > 1 {
            return Ok(None);
        }
        Ok(Some(LinearTerm {
            scale: self.scale.clone(),
            base: self
                .lower
                .first()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            arg: copy_algebraic(&self.upper[0], m)?,
            shift: Q::zero(),
            valid: self.signs.iter().map(Option::is_some).collect(),
        }))
    }

    pub(super) fn to_rational(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<LogRational>> {
        if self.alg.is_some() || self.upper.is_empty() || self.lower.len() > self.upper.len() {
            return Ok(None);
        }
        if self.upper.len() > MAX_DEGREE || self.lower.len() > MAX_DEGREE {
            return Ok(None);
        }
        let base = if self.lower.is_empty() {
            None
        } else if self.lower.len() == self.upper.len() {
            Some(copy_algebraic(&self.lower[0], m)?)
        } else {
            return Ok(None);
        };
        let valid: Vec<bool> = self.signs.iter().map(Option::is_some).collect();
        let tpl = LogRational::atom(base, copy_algebraic(&self.upper[0], m)?, valid, m)?;
        tpl.align_product(self, line, m)
    }

    fn delta(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let Some(alg_ratio) = proportional_alg(self.alg.as_ref(), other.alg.as_ref(), m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let n = self.upper.len() + self.lower.len() + other.upper.len() + other.lower.len();
        m.pay(n, n.saturating_mul(size_of::<&Value>()))?;
        let u = self.upper.iter().chain(&other.lower).collect();
        let v = self.lower.iter().chain(&other.upper).collect();
        let k = self
            .scale
            .checked_mul(&alg_ratio, m.bits())?
            .checked_div(&other.scale, m.bits())?;
        let (k, pair) = reduce(u, v, k, m)?;
        let Some((x, y)) = pair else {
            let s = k.checked_sub(&Q::one(), m.bits())?.sign_i8();
            return Ok(vec![Some(s); line.len()]);
        };
        ratio_minus_one(x, y, &k, line, m)
    }

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let rhs = Self {
            scale: level.clone(),
            alg: None,
            upper: vec![],
            lower: vec![],
            signs: vec![Some(level.sign_i8()); line.len()],
        };
        let cells = compare_pair(self, &rhs, line, m)?;
        Ok(cells
            .into_iter()
            .map(|c| (c.left && c.right).then_some(c.difference))
            .collect())
    }

    pub(super) fn compare(
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let (Some(a), Some(b)) = (Self::from_value(l, line, m)?, Self::from_value(r, line, m)?)
        else {
            return Err(CertError::UnsupportedOperator);
        };
        compare_pair(&a, &b, line, m)
    }
}

fn compare_pair(
    a: &LogProduct,
    b: &LogProduct,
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
