//! Independent replay for real logarithmic products, same-base logarithmic
//! rational functions, linear combinations, and nested logarithmic towers.
use super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};

mod align;
mod nested;
mod product;
mod rational;
mod roots;
mod sum;

use align::plain_constant_raw;
use nested::NestedLog;
use product::LogProduct;
use rational::LogRational;

#[derive(Debug)]
pub(in crate::real) struct Log(LogKind);

#[derive(Debug)]
enum LogKind {
    Product(LogProduct),
    Rational(LogRational),
    Nested(NestedLog),
}

impl Log {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        match &self.0 {
            LogKind::Product(p) => Ok(Self(LogKind::Product(p.duplicate(m)?))),
            LogKind::Rational(r) => Ok(Self(LogKind::Rational(r.duplicate(m)?))),
            LogKind::Nested(n) => Ok(Self(LogKind::Nested(n.duplicate(m)?))),
        }
    }

    pub(super) fn restrict_valid(&mut self, mask: &[bool]) {
        match &mut self.0 {
            LogKind::Product(p) => p.restrict_valid(mask),
            LogKind::Rational(r) => align::intersect_mask(&mut r.valid, mask),
            LogKind::Nested(n) => n.restrict_valid(mask),
        }
    }

    pub(super) fn domain(&self) -> Box<dyn Iterator<Item = bool> + '_> {
        match &self.0 {
            LogKind::Product(p) => Box::new(p.signs.iter().map(Option::is_some)),
            LogKind::Rational(r) => Box::new(r.valid.iter().copied()),
            LogKind::Nested(n) => Box::new(n.signs.iter().map(Option::is_some)),
        }
    }

    pub(super) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        match &self.0 {
            LogKind::Product(p) => Ok(p.signs.iter().map(Option::is_some).collect()),
            LogKind::Rational(r) => r.defined_mask(line, m),
            LogKind::Nested(n) => Ok(n.signs.iter().map(Option::is_some).collect()),
        }
    }

    pub(super) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        match &self.0 {
            LogKind::Product(p) => {
                m.pay(p.signs.len(), 2 * p.signs.len())?;
                Ok(p.signs.clone())
            }
            LogKind::Rational(r) => r.signs(line, m),
            LogKind::Nested(n) => {
                m.pay(n.signs.len(), 2 * n.signs.len())?;
                Ok(n.signs.clone())
            }
        }
    }

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        match &self.0 {
            LogKind::Product(p) => p.compare_with_rat(level, line, m),
            LogKind::Rational(r) => r.compare_with_rat(level, line, m),
            LogKind::Nested(n) => n.compare_with_rat(level, line, m),
        }
    }

    fn as_rational(&self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Option<LogRational>> {
        match &self.0 {
            LogKind::Rational(r) => r.duplicate(m).map(Some),
            LogKind::Product(p) => p.to_rational(line, m),
            LogKind::Nested(_) => Ok(None),
        }
    }

    fn as_linear_term(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<product::LinearTerm>> {
        match &self.0 {
            LogKind::Product(p) => p.as_linear_term(m),
            LogKind::Rational(r) => r.as_linear_term(line, m),
            LogKind::Nested(_) => Ok(None),
        }
    }

    fn depth(&self) -> u8 {
        match &self.0 {
            LogKind::Nested(n) => n.depth,
            _ => 1,
        }
    }

    pub(super) fn read(
        argument: &Value,
        base: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if let Value::Log(inner) = argument {
            return NestedLog::wrap(inner, base, line, m).map(|n| Self(LogKind::Nested(n)));
        }
        LogProduct::read(argument, base, line, m).map(|p| Self(LogKind::Product(p)))
    }

    pub(super) fn unary(
        op: Op,
        a: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        match (op, &a.0) {
            (Op::Negate, LogKind::Product(p)) => {
                let mut out = p.duplicate(m)?;
                out.scale = out.scale.neg();
                for s in out.signs.iter_mut().flatten() {
                    *s = -*s;
                }
                Ok(Self(LogKind::Product(out)))
            }
            (Op::Negate, LogKind::Rational(r)) => {
                Ok(Self(LogKind::Rational(r.duplicate(m)?.negate(m)?)))
            }
            (Op::Negate, LogKind::Nested(n)) => {
                let mut out = n.duplicate(m)?;
                out.scale = out.scale.neg();
                for s in out.signs.iter_mut().flatten() {
                    *s = -*s;
                }
                Ok(Self(LogKind::Nested(out)))
            }
            (Op::Abs, LogKind::Rational(r)) => {
                Ok(Self(LogKind::Rational(r.duplicate(m)?.apply_abs())))
            }
            (Op::Abs, LogKind::Product(p)) => {
                if let Some(r) = p.to_rational(line, m)? {
                    return Ok(Self(LogKind::Rational(r.apply_abs())));
                }
                Err(CertError::UnsupportedOperator)
            }
            (Op::Abs, LogKind::Nested(n)) => {
                let mut out = n.duplicate(m)?;
                out.abs = true;
                for s in out.signs.iter_mut().flatten() {
                    *s = s.abs();
                }
                Ok(Self(LogKind::Nested(out)))
            }
            _ => Err(CertError::UnsupportedOperator),
        }
    }

    pub(super) fn power(
        a: &Self,
        exponent: &Scalar,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let (p, q) = exponent.constant(m)?.exponent()?;
        if q != 1 {
            return Err(CertError::UnsupportedOperator);
        }
        let Some(r) = a.as_rational(line, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        Ok(Self(LogKind::Rational(r.pow_int(p, m)?)))
    }

    pub(super) fn binary(
        op: Op,
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if matches!(op, Op::Multiply | Op::Divide) {
            if let Some(out) = NestedLog::try_scale(op, l, r, line, m)? {
                return Ok(Self(LogKind::Nested(out)));
            }
            if !matches!(l, Value::Log(x) if matches!(x.0, LogKind::Rational(_)))
                && !matches!(r, Value::Log(y) if matches!(y.0, LogKind::Rational(_)))
                && let Some(out) = LogProduct::try_binary(op, l, r, line, m)?
            {
                return Ok(Self(LogKind::Product(out)));
            }
            if let Some(rat) = try_rational_binary(op, l, r, line, m)? {
                return Ok(Self(LogKind::Rational(rat)));
            }
            return Err(CertError::UnsupportedOperator);
        }
        if matches!(op, Op::Add | Op::Subtract) {
            if let Some(rat) = try_rational_binary(op, l, r, line, m)? {
                return Ok(Self(LogKind::Rational(rat)));
            }
            if let Some(prod) = sum::try_combine_sum(op, l, r, line, m)? {
                return Ok(Self(LogKind::Product(prod)));
            }
        }
        Err(CertError::UnsupportedOperator)
    }

    pub(super) fn compare(
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        if matches!(l, Value::Log(x) if matches!(x.0, LogKind::Nested(_)))
            || matches!(r, Value::Log(y) if matches!(y.0, LogKind::Nested(_)))
        {
            return NestedLog::compare(l, r, line, m);
        }
        if matches!(l, Value::Log(x) if matches!(x.0, LogKind::Rational(_)))
            || matches!(r, Value::Log(y) if matches!(y.0, LogKind::Rational(_)))
        {
            return compare_rational_values(l, r, line, m);
        }
        match LogProduct::compare(l, r, line, m) {
            Ok(cells) => Ok(cells),
            Err(CertError::UnsupportedOperator) => compare_rational_values(l, r, line, m),
            Err(e) => Err(e),
        }
    }
}

fn value_to_rational(
    x: &Value,
    tpl: &LogRational,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRational>> {
    if let Some(c) = plain_constant_raw(x, m)? {
        let mask = align::value_valid_mask(x, line, m)?;
        return tpl.constant_like(c, &mask, m).map(Some);
    }
    let Value::Log(log) = x else {
        return Ok(None);
    };
    match &log.0 {
        LogKind::Rational(r) => tpl.align_rational(r, line, m),
        LogKind::Product(p) => tpl.align_product(p, line, m),
        LogKind::Nested(_) => Ok(None),
    }
}

fn try_rational_binary(
    op: Op,
    l: &Value,
    r: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRational>> {
    let tpl = match (l, r) {
        (Value::Log(x), _) => x.as_rational(line, m)?,
        (_, Value::Log(y)) => y.as_rational(line, m)?,
        _ => None,
    };
    let Some(tpl) = tpl else {
        return Ok(None);
    };
    let (Some(a), Some(d)) = (
        value_to_rational(l, &tpl, line, m)?,
        value_to_rational(r, &tpl, line, m)?,
    ) else {
        return Ok(None);
    };
    LogRational::binary(op, &a, &d, m).map(Some)
}

fn compare_rational_values(
    l: &Value,
    r: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    let tpl = match (l, r) {
        (Value::Log(x), _) => x.as_rational(line, m)?,
        (_, Value::Log(y)) => y.as_rational(line, m)?,
        _ => None,
    };
    if let Some(tpl) = tpl
        && let (Some(a), Some(d)) = (
            value_to_rational(l, &tpl, line, m)?,
            value_to_rational(r, &tpl, line, m)?,
        )
    {
        return LogRational::compare(&a, &d, line, m);
    }
    let left_ok = align::value_valid_mask(l, line, m)?;
    let right_ok = align::value_valid_mask(r, line, m)?;
    let Some(diff) = sum::try_combine_sum(Op::Subtract, l, r, line, m)? else {
        return Err(CertError::UnsupportedOperator);
    };
    m.pay(line.len(), line.len().saturating_mul(16))?;
    let mut out = Vec::with_capacity(line.len());
    for i in 0..line.len() {
        let difference = if left_ok[i] && right_ok[i] {
            diff.signs[i].ok_or(CertError::ProblemConclusionMismatch)?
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
