//! Unified checked logarithms in `math-cert`: `LogRat` with `LogProd` fallback.
use super::exp::alg::{intersect_valid, value_defined};
use super::{CertError, Meter, Op, OrderingCell, Result, SignDomain, Value};

mod combine;
mod eval;
mod poly;
mod prod;
mod rat;

pub(super) use eval::try_const_base_power;
use prod::LogProd;
pub(super) use prod::{copy_algebraic, primitive};
pub(super) use rat::{LogBase, LogRat};

#[derive(Debug)]
pub(in crate::real) enum Log {
    Rat(LogRat),
    Prod(LogProd),
}

impl Log {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        match self {
            Self::Rat(r) => Ok(Self::Rat(r.duplicate(m)?)),
            Self::Prod(p) => Ok(Self::Prod(p.duplicate(m)?)),
        }
    }

    pub(super) fn read(
        argument: &Value,
        base: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        LogRat::read_value(argument, base, line, m)
    }

    pub(super) fn binary(
        op: Op,
        l: &Value,
        r: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let Some(r) = r else {
            let Value::Log(lg) = l else {
                return Err(CertError::UnsupportedOperator);
            };
            return Ok(Value::Log(Box::new(match lg.as_ref() {
                Self::Rat(rat) => Self::Rat(rat.duplicate(m)?.negate()),
                Self::Prod(p) => Self::Prod(p.duplicate(m)?.negate()),
            })));
        };
        if let Some(rat) = LogRat::combine_value(op, l, r, line, m)? {
            return Ok(Value::Log(Box::new(Self::Rat(rat))));
        }
        if matches!(op, Op::Multiply | Op::Divide) {
            if let (Some(a), Some(d)) = (
                LogProd::from_value(l, line, m)?,
                LogProd::from_value(r, line, m)?,
            ) {
                return Ok(Value::Log(Box::new(Self::Prod(a.combine(
                    d,
                    op == Op::Divide,
                    line,
                    m,
                )?))));
            }
            return Ok(Value::Factored(Box::new(super::exp::Factored::combine(
                op, l, r, line, m,
            )?)));
        }
        Err(CertError::UnsupportedOperator)
    }

    pub(super) fn int_power(&self, k: i64, m: &mut Meter<'_>) -> Result<Self> {
        match self {
            Self::Rat(r) => Ok(Self::Rat(r.duplicate(m)?.int_power(k, m)?)),
            Self::Prod(_) => Err(CertError::UnsupportedOperator),
        }
    }

    pub(super) fn apply_mask(&mut self, mask: &[bool], m: &mut Meter<'_>) -> Result<()> {
        m.pay(mask.len(), 0)?;
        match self {
            Self::Rat(r) => r.valid = intersect_valid(&r.valid, mask, m)?,
            Self::Prod(p) => p.apply_mask(mask),
        }
        Ok(())
    }

    pub(super) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        match self {
            Self::Rat(r) => r.defined_mask(line, m),
            Self::Prod(p) => Ok(p.domain()),
        }
    }

    pub(super) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        match self {
            Self::Rat(r) => r.eval_signs(line, m),
            Self::Prod(p) => p.signs(m),
        }
    }

    pub(super) fn compare(
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        if let Some(diff) = LogRat::combine_value(Op::Subtract, l, r, line, m)? {
            let l_def = value_defined(l, line, m)?;
            let r_def = value_defined(r, line, m)?;
            let d_signs = diff.eval_signs(line, m)?;
            m.pay(line.len(), line.len().saturating_mul(8))?;
            let mut out = Vec::with_capacity(line.len());
            for i in 0..line.len() {
                let (ld, rd) = (l_def[i], r_def[i]);
                let difference = if ld && rd {
                    d_signs[i].ok_or(CertError::CompletenessUnproved)?
                } else {
                    0
                };
                out.push(OrderingCell {
                    left: ld,
                    right: rd,
                    difference,
                });
            }
            return Ok(out);
        }
        let a = LogProd::from_value(l, line, m)?.ok_or(CertError::UnsupportedOperator)?;
        let b = LogProd::from_value(r, line, m)?.ok_or(CertError::UnsupportedOperator)?;
        LogProd::compare_two(&a, &b, line, m)
    }
}
