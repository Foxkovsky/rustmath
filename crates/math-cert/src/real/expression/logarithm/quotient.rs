//! Checked logarithmic quotient addition and subtraction (`n1/D1 +/- n2/D2`,
//! subsuming reciprocal sums and homogeneous degree-2 log quotients) in
//! `math-cert`.
use super::super::domain::mask_value;
use super::super::exp::alg::{
    alg_scale, const_alg, copy_alg, intersect_valid, plain_const_with_mask,
};
use super::super::exp::factored::Factored;
use super::super::exp::lin_combo::LinCombo;
use super::super::exp::lin_lift::trans_proportional_ratio;
use super::super::{Meter, Op, Q, Result, SignDomain, Value};
use super::laws::as_recip_log;
use super::{Log, LogRat};

struct LogQuot {
    num: Value,
    den: Vec<LogRat>,
    valid: Vec<bool>,
}

fn lin_log_from_poly(
    lr: &LogRat,
    p: &[Q],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if p.len() <= 1 {
        return Ok(const_alg(p.first().cloned().unwrap_or_else(Q::zero), line));
    }
    Ok(Value::Log(Box::new(Log::Rat(LogRat {
        base: lr.base.duplicate(m)?,
        arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
        arg_den: Box::new(copy_alg(&lr.arg_den, m)?),
        num: p.to_vec(),
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: lr.valid.clone(),
    }))))
}

fn copy_quot_num(v: &Value, neg: bool, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    let raw = match v {
        Value::LinCombo(lc) => {
            let dup = lc.duplicate(m)?;
            return Ok(Value::LinCombo(Box::new(if neg {
                dup.negate(line, m)?
            } else {
                dup
            })));
        }
        Value::Log(lg) => Value::Log(Box::new(lg.duplicate(m)?)),
        Value::Factored(f) => Value::Factored(Box::new(f.duplicate(m)?)),
        _ => copy_alg(v, m)?,
    };
    if !neg {
        return Ok(raw);
    }
    let neg1 = Q::from_pair(-1, 1, m.bits())?;
    match &raw {
        Value::Log(_) => Log::binary(Op::Multiply, &const_alg(neg1, line), Some(&raw), line, m),
        Value::Factored(f) => Ok(Value::Factored(Box::new(f.duplicate(m)?.negate()))),
        _ => alg_scale(&raw, &neg1, line, m),
    }
}

fn extract_factored_quot(
    f: &Factored,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogQuot>> {
    if !f.exact
        || !f.guards.is_empty()
        || !(1..=2).contains(&f.den.len())
        || f.den.iter().chain(&f.num).any(|(_, even)| *even)
    {
        return Ok(None);
    }
    let mut den = Vec::with_capacity(f.den.len());
    for (d, _) in &f.den {
        let Value::Log(lg) = d else {
            return Ok(None);
        };
        let Log::Rat(lr) = lg.as_ref() else {
            return Ok(None);
        };
        if !lr.guards.is_empty() || lr.linear_parts().is_none() {
            return Ok(None);
        }
        den.push(lr.duplicate(m)?);
    }
    let valid = f.defined_mask(line, m)?;
    let num = if f.sign == 0 {
        const_alg(Q::zero(), line)
    } else if f.num.is_empty() {
        const_alg(Q::from_pair(i64::from(f.sign), 1, m.bits())?, line)
    } else if f.num.len() == 1 {
        copy_quot_num(&f.num[0].0, f.sign < 0, line, m)?
    } else {
        let mut num_f = f.duplicate(m)?;
        num_f.den.clear();
        Value::Factored(Box::new(num_f))
    };
    Ok(Some(LogQuot { num, den, valid }))
}

fn extract_log_quot(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogQuot>> {
    match v {
        Value::Log(lg) => match lg.as_ref() {
            Log::Rat(lr) => {
                if let Some((u, c)) = as_recip_log(lr, line, m)? {
                    return Ok(Some(LogQuot {
                        num: const_alg(c, line),
                        den: vec![u],
                        valid: lr.defined_mask(line, m)?,
                    }));
                }
                if lr.guards.is_empty() && lr.den.len() == 2 && lr.num.len() <= 2 {
                    let num = lin_log_from_poly(lr, &lr.num, line, m)?;
                    let den_lr = LogRat {
                        base: lr.base.duplicate(m)?,
                        arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
                        arg_den: Box::new(copy_alg(&lr.arg_den, m)?),
                        num: lr.den.clone(),
                        den: vec![Q::one()],
                        guards: Vec::new(),
                        valid: lr.valid.clone(),
                    };
                    return Ok(Some(LogQuot {
                        num,
                        den: vec![den_lr],
                        valid: lr.defined_mask(line, m)?,
                    }));
                }
                Ok(None)
            }
            Log::Prod(lp) => {
                Ok(lp
                    .try_as_log_rat_quotient(line, m)?
                    .map(|(num, den_lr, valid)| LogQuot {
                        num,
                        den: vec![den_lr],
                        valid,
                    }))
            }
        },
        Value::Factored(f) => extract_factored_quot(f, line, m),
        Value::Scalar(_) => Ok(
            plain_const_with_mask(v, line, m)?.map(|(c, valid)| LogQuot {
                num: const_alg(c, line),
                den: Vec::new(),
                valid,
            }),
        ),
        _ => Ok(None),
    }
}

fn same_log_den(
    a: &LogRat,
    b: &LogRat,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let va = Some(Value::Log(Box::new(Log::Rat(a.duplicate(m)?))));
    let vb = Some(Value::Log(Box::new(Log::Rat(b.duplicate(m)?))));
    Ok(trans_proportional_ratio(&va, &vb, valid, line, m)?.is_some_and(|r| r == Q::one()))
}

fn mul_num_by_logs(
    mut num: Value,
    logs: &[&LogRat],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    for lr in logs {
        let lv = Value::Log(Box::new(Log::Rat(lr.duplicate(m)?)));
        num = match &num {
            Value::Scalar(_) | Value::Log(_) => {
                Log::binary(Op::Multiply, &num, Some(&lv), line, m)?
            }
            _ => Value::Factored(Box::new(Factored::combine(
                Op::Multiply,
                &num,
                &lv,
                line,
                m,
            )?)),
        };
    }
    Ok(num)
}

fn merge_common_den(
    l_den: &[LogRat],
    r_den: &[LogRat],
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Vec<LogRat>, Vec<usize>)>> {
    let mut common: Vec<LogRat> = Vec::with_capacity(2);
    for d in l_den {
        common.push(d.duplicate(m)?);
    }
    let mut r_idx = Vec::with_capacity(r_den.len());
    for d in r_den {
        let mut hit = None;
        for (idx, prev) in common.iter().enumerate() {
            if same_log_den(prev, d, valid, line, m)? {
                hit = Some(idx);
                break;
            }
        }
        if let Some(idx) = hit {
            r_idx.push(idx);
        } else {
            if common.len() >= 2 {
                return Ok(None);
            }
            r_idx.push(common.len());
            common.push(d.duplicate(m)?);
        }
    }
    Ok(Some((common, r_idx)))
}

/// Combines logarithmic quotients `n1/D1 +/- n2/D2` (subsuming reciprocal sums
/// `c1/L1 +/- c2/L2` and homogeneous degree-2 quotients `u1/v1 +/- u2/v2 +/- c`)
/// into a `Factored` expression over the deduplicated common denominator,
/// keeping all denominator poles even if the numerator simplifies to `0`.
pub(in crate::real::expression) fn try_log_quotient_sum(
    op: Op,
    l: &Value,
    r: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if !matches!(op, Op::Add | Op::Subtract) {
        return Ok(None);
    }
    let (Some(ql), Some(qr)) = (extract_log_quot(l, line, m)?, extract_log_quot(r, line, m)?)
    else {
        return Ok(None);
    };
    if ql.den.is_empty() && qr.den.is_empty() {
        return Ok(None);
    }
    let valid = intersect_valid(&ql.valid, &qr.valid, m)?;
    let Some((common, r_in_common)) = merge_common_den(&ql.den, &qr.den, &valid, line, m)? else {
        return Ok(None);
    };
    let miss_l: Vec<&LogRat> = common[ql.den.len()..].iter().collect();
    let miss_r: Vec<&LogRat> = common
        .iter()
        .enumerate()
        .filter(|(idx, _)| !r_in_common.contains(idx))
        .map(|(_, d)| d)
        .collect();
    let lhs_n = mul_num_by_logs(ql.num, &miss_l, line, m)?;
    let rhs_n = mul_num_by_logs(qr.num, &miss_r, line, m)?;
    let Ok(num_sum) = LinCombo::combine(op, &lhs_n, &rhs_n, line, m) else {
        return Ok(None);
    };
    let mut acc = num_sum;
    for d in common {
        let dv = Value::Log(Box::new(Log::Rat(d)));
        acc = Value::Factored(Box::new(Factored::combine(Op::Divide, &acc, &dv, line, m)?));
    }
    Ok(Some(mask_value(&acc, &valid, m)?))
}
