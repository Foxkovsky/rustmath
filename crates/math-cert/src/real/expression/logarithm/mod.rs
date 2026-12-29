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
mod quotient;
mod rat;
mod reduce_var;

pub(super) use eval::try_const_base_power;
pub(in crate::real::expression) use poly::{push_guard, subst_affine};
use prod::LogProd;
pub(super) use prod::{copy_algebraic, primitive};
pub(in crate::real::expression) use quotient::try_log_quotient_sum;
pub(in crate::real::expression) use rat::{LogBase, LogRat};
pub(in crate::real::expression) use reduce_var::{
    match_varexp_power_pair, try_var_log_base_swap, try_var_log_collapse,
};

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

fn cells_from_diff(
    l: &Value,
    r: &Value,
    d_signs: &[Option<i8>],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    let l_def = value_defined(l, line, m)?;
    let r_def = value_defined(r, line, m)?;
    m.pay(line.len(), line.len().saturating_mul(8))?;
    (0..line.len())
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
        .collect()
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
            if let Some(v) = quotient::try_log_quotient_sum(op, l, r, line, m)? {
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
            let d_signs = diff.eval_signs(line, m)?;
            return cells_from_diff(l, r, &d_signs, line, m);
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
        if LogProd::can_lift(l, line, m)?
            && LogProd::can_lift(r, line, m)?
            && let Some(a) = LogProd::from_value(l, line, m)?
            && let Some(b) = LogProd::from_value(r, line, m)?
            && let Ok(cells) = LogProd::compare_two(&a, &b, line, m)
        {
            return Ok(cells);
        }
        if let Some(diff) = quotient::try_log_quotient_sum(Op::Subtract, l, r, line, m)? {
            let d_signs = diff.signs(line, m)?;
            return cells_from_diff(l, r, &d_signs, line, m);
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

fn same_base_pos_monomial(sb: &super::same_base::SameBase) -> Option<(Q, i32, bool)> {
    let (c, e) = sb
        .pos
        .as_ref()
        .filter(|p| p.guards.is_empty())
        .and_then(super::same_base::Branch::as_monomial)
        .filter(|(c, e)| c.sign_i8() > 0 && *e != 0)?;
    let two_sided = match &sb.neg {
        None => false,
        Some(neg) if !neg.guards.is_empty() => return None,
        Some(neg) => match neg.as_monomial() {
            Some((cn, _)) if cn.sign_i8() < 0 => false,
            Some((cn, en)) if cn == c && en == e => true,
            _ => return None,
        },
    };
    Some((c, e, two_sided))
}

pub(super) fn try_collapse_same_base_arg(
    arg: &Value,
    rb: &Q,
    pb: i64,
    qb: u32,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Value::SameBase(sb) = arg else {
        return Ok(None);
    };
    if sb.index == 0
        || (sb.base_num.len() <= 1 && sb.base_den.len() <= 1)
        || sb.zero.as_ref().is_some_and(|z| z.sign_i8() > 0)
    {
        return Ok(None);
    }
    let Some((c, e, two_sided)) = same_base_pos_monomial(sb) else {
        return Ok(None);
    };
    let Some(m_c) = exact_log_int(&c, rb, m)? else {
        return Ok(None);
    };
    let bits = m.bits();
    let scale = poly::reduced_rat(i64::from(qb), pb, bits)?;
    let (h_num, h_den, eff_den) = if two_sided {
        let idx2 = i64::from(sb.index)
            .checked_mul(2)
            .ok_or(CertError::UnsupportedOperator)?;
        (
            m.product(&sb.base_num, &sb.base_num)?,
            m.product(&sb.base_den, &sb.base_den)?,
            idx2,
        )
    } else {
        super::Scalar::charge_copy(&sb.base_num, m)?;
        super::Scalar::charge_copy(&sb.base_den, m)?;
        (
            sb.base_num.clone(),
            sb.base_den.clone(),
            i64::from(sb.index),
        )
    };
    m.pay(valid.len(), valid.len().saturating_mul(2))?;
    let slope = poly::reduced_rat(i64::from(e), eff_den, bits)?.checked_mul(&scale, bits)?;
    let c0 = Q::from_pair(m_c, 1, bits)?.checked_mul(&scale, bits)?;
    let h_val = Value::Scalar(super::Scalar::checked(h_num, h_den, valid.to_vec()));
    Ok(Some(LogRat::atom(
        LogBase::Prim(rb.clone()),
        h_val,
        vec![c0, slope],
        vec![Q::one()],
        Vec::new(),
        valid.to_vec(),
        line,
    )))
}
