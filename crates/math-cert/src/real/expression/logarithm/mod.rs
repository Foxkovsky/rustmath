//! Unified checked logarithms in `math-cert`: `LogRat` with `LogProd` fallback.
use super::exp::alg::{alg_binary, alg_scale, const_alg, intersect_valid, value_defined};
use super::exp::poly::exact_log_int;
use super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};

mod align_base;
mod combine;
mod eval;
mod laws;
mod poly;
mod prod;
mod rat;
mod reduce_var;

pub(super) use eval::try_const_base_power;
pub(in crate::real::expression) use poly::subst_affine;
use prod::LogProd;
pub(super) use prod::{copy_algebraic, primitive};
pub(in crate::real::expression) use rat::{LogBase, LogRat};
pub(in crate::real::expression) use reduce_var::{match_varexp_power_pair, try_var_log_collapse};

#[derive(Debug)]
pub(in crate::real) enum Log {
    Rat(LogRat),
    Prod(LogProd),
}

fn const_log_rat(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Vec<bool>)>> {
    let Value::Log(lg) = v else { return Ok(None) };
    let Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    if lr.num.len() > 1 || lr.den.len() != 1 {
        return Ok(None);
    }
    let c = lr
        .num
        .first()
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(&lr.den[0], m.bits())?;
    Ok(Some((c, lr.defined_mask(line, m)?)))
}

fn mask_cells(cells: &mut [OrderingCell], mask: &[bool], is_left: bool) {
    for (cell, &ok) in cells.iter_mut().zip(mask) {
        if !ok {
            if is_left {
                cell.left = false;
            } else {
                cell.right = false;
            }
            cell.difference = 0;
        }
    }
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
            if LogProd::can_lift(l, line, m)?
                && LogProd::can_lift(r, line, m)?
                && let Some(a) = LogProd::from_value(l, line, m)?
                && let Some(d) = LogProd::from_value(r, line, m)?
            {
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
        if matches!(op, Op::Add | Op::Subtract) {
            if let Some(v) = laws::try_reciprocal_sum(op, l, r, line, m)? {
                return Ok(v);
            }
            return super::exp::LinCombo::combine(op, l, r, line, m);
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
        if let Some((c, l_def)) = const_log_rat(l, line, m)? {
            let mut cells = const_alg(c, line).compare(r, line, m)?;
            mask_cells(&mut cells, &l_def, true);
            return Ok(cells);
        }
        if let Some((c, r_def)) = const_log_rat(r, line, m)? {
            let mut cells = l.compare(&const_alg(c, line), line, m)?;
            mask_cells(&mut cells, &r_def, false);
            return Ok(cells);
        }
        if let Some(diff) = laws::try_reciprocal_sum(Op::Subtract, l, r, line, m)? {
            let l_def = value_defined(l, line, m)?;
            let r_def = value_defined(r, line, m)?;
            let d_signs = diff.signs(line, m)?;
            m.pay(line.len(), line.len().saturating_mul(8))?;
            return (0..line.len())
                .map(|i| {
                    let (ld, rd) = (l_def[i], r_def[i]);
                    let difference = if ld && rd {
                        d_signs[i].ok_or(CertError::CompletenessUnproved)?
                    } else {
                        0
                    };
                    Ok(OrderingCell {
                        left: ld,
                        right: rd,
                        difference,
                    })
                })
                .collect();
        }
        if LogProd::can_lift(l, line, m)?
            && LogProd::can_lift(r, line, m)?
            && let Some(a) = LogProd::from_value(l, line, m)?
            && let Some(b) = LogProd::from_value(r, line, m)?
        {
            return LogProd::compare_two(&a, &b, line, m);
        }
        super::exp::LinCombo::compare_values(l, r, line, m)
    }
}

pub(super) fn try_collapse_exp_arg(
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
    let scale = poly::reduced_rat(i64::from(qb), pb, bits)?;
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
    Ok(Some(eval::apply_valid_mask_alg(raw, valid, m)?))
}
