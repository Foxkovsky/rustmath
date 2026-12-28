//! Commensurate-base linear combination folding for independent logarithmic replay.
use super::super::{CertError, Meter, Op, Q, Result, SignDomain, Value};
use super::align::{intersect_mask, one, plain_constant_raw, power_val, ratio, value_valid_mask};
use super::product::{LinearTerm, LogProduct};
use malachite_base::num::arithmetic::traits::Gcd;

const MAX_COMBINE_EXP: u32 = 16;

struct LinearOrConst {
    term: Option<LinearTerm>,
    shift: Q,
    valid: Vec<bool>,
}

fn as_linear_or_const(
    x: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LinearOrConst>> {
    if let Some(c) = plain_constant_raw(x, m)? {
        return Ok(Some(LinearOrConst {
            term: None,
            shift: c,
            valid: value_valid_mask(x, line, m)?,
        }));
    }
    let Value::Log(log) = x else {
        return Ok(None);
    };
    let Some(term) = log.as_linear_term(line, m)? else {
        return Ok(None);
    };
    let shift = term.shift.clone();
    let valid = term.valid.clone();
    Ok(Some(LinearOrConst {
        term: Some(term),
        shift,
        valid,
    }))
}

fn signed_pow(base: &Value, exp: i64, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    if exp == 0 {
        return Ok(one(line));
    }
    let mag = u32::try_from(exp.unsigned_abs()).map_err(|_| CertError::UnsupportedOperator)?;
    if mag > MAX_COMBINE_EXP {
        return Err(CertError::UnsupportedOperator);
    }
    let p = power_val(base, i64::from(mag), line, m)?;
    if exp > 0 {
        Ok(p)
    } else {
        Value::arithmetic(Op::Divide, &[&one(line), &p], line, m)
    }
}

pub(super) fn try_combine_sum(
    op: Op,
    l: &Value,
    r: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogProduct>> {
    let (Some(mut a), Some(b)) = (
        as_linear_or_const(l, line, m)?,
        as_linear_or_const(r, line, m)?,
    ) else {
        return Ok(None);
    };
    intersect_mask(&mut a.valid, &b.valid);
    let sub = op == Op::Subtract;
    let c = if sub {
        a.shift.checked_sub(&b.shift, m.bits())?
    } else {
        a.shift.checked_add(&b.shift, m.bits())?
    };
    let (t1, t2) = match (a.term, b.term) {
        (Some(x), Some(mut y)) => {
            if sub {
                y.scale = y.scale.neg();
            }
            (x, Some(y))
        }
        (Some(x), None) => (x, None),
        (None, Some(mut y)) => {
            if sub {
                y.scale = y.scale.neg();
            }
            (y, None)
        }
        (None, None) => return Ok(None),
    };
    fold_linear_terms(&t1, t2.as_ref(), &c, &a.valid, line, m)
}

fn common_integer_exponents(
    r1: &Q,
    r2: &Q,
    c: &Q,
    bits: u64,
) -> Result<Option<(u32, i64, i64, i64)>> {
    let denom = |q: &Q| -> Result<u32> { Ok(if q.is_zero() { 1 } else { q.exponent()?.1 }) };
    let (d1, d2, dc) = (denom(r1)?, denom(r2)?, denom(c)?);
    let l12 = (d1 / d1.gcd(d2))
        .checked_mul(d2)
        .ok_or(CertError::UnsupportedOperator)?;
    let lcm = (l12 / l12.gcd(dc))
        .checked_mul(dc)
        .ok_or(CertError::UnsupportedOperator)?;
    if lcm > MAX_COMBINE_EXP {
        return Ok(None);
    }
    let df = Q::from_pair(i64::from(lcm), 1, bits)?;
    let (n1, q1) = r1.checked_mul(&df, bits)?.exponent()?;
    let (n2, q2) = r2.checked_mul(&df, bits)?.exponent()?;
    let (nc, qc) = c.checked_mul(&df, bits)?.exponent()?;
    if q1 != 1
        || q2 != 1
        || qc != 1
        || n1
            .unsigned_abs()
            .max(n2.unsigned_abs())
            .max(nc.unsigned_abs())
            > u64::from(MAX_COMBINE_EXP)
    {
        return Ok(None);
    }
    Ok(Some((lcm, n1, n2, nc)))
}

fn fold_linear_terms(
    t1: &LinearTerm,
    t2: Option<&LinearTerm>,
    c: &Q,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogProduct>> {
    let bits = m.bits();
    let base = t1.base.as_ref();
    let r2 = match (t2, base) {
        (None, _) => Q::zero(),
        (Some(y), None) if y.base.is_none() => y.scale.clone(),
        (Some(y), Some(b1)) => {
            let Some(b2) = &y.base else {
                return Ok(None);
            };
            let Some(k) = ratio(b2, b1, m)? else {
                return Ok(None);
            };
            y.scale.checked_div(&k, bits)?
        }
        _ => return Ok(None),
    };
    if base.is_none() && !c.is_zero() {
        return Ok(None);
    }
    let Some((lcm, n1, n2, nc)) = common_integer_exponents(&t1.scale, &r2, c, bits)? else {
        return Ok(None);
    };
    let mut arg = signed_pow(&t1.arg, n1, line, m)?;
    if let Some(y) = t2
        && n2 != 0
    {
        let p2 = signed_pow(&y.arg, n2, line, m)?;
        arg = Value::arithmetic(Op::Multiply, &[&arg, &p2], line, m)?;
    }
    if let Some(b1) = base
        && nc != 0
    {
        let pc = signed_pow(b1, nc, line, m)?;
        arg = Value::arithmetic(Op::Multiply, &[&arg, &pc], line, m)?;
    }
    let mut out = LogProduct::read(&arg, base, line, m)?;
    out.scale = Q::from_pair(1, i64::from(lcm), bits)?;
    out.restrict_valid(valid);
    Ok(Some(out))
}
