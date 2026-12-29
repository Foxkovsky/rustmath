//! Independent algebraic-operand helpers shared by `Exp` and `Factored`
//! replay in `math-cert`.
use super::super::super::arithmetic::{P, constant, reduce};
pub(in crate::real::expression) use super::super::logarithm::copy_algebraic as copy_alg;
use super::super::logarithm::{Log, LogBase};
use super::super::{CertError, Form, Meter, Op, Q, Result, Scalar, SignDomain, Value, restrict};
use super::poly::{MAX_ALIGN_SCALE, MAX_SHIFT, poly_deg};
use crate::poly_q;

pub(in crate::real::expression) const MAX_NEST_DEPTH: u8 = 3;

pub(in crate::real::expression) fn is_algebraic(v: &Value) -> bool {
    matches!(v, Value::Scalar(_) | Value::SameBase(_) | Value::Radical(_))
}

pub(in crate::real::expression) fn nest_depth(v: &Value) -> u8 {
    match v {
        Value::Scalar(_) | Value::SameBase(_) | Value::Radical(_) => 0,
        Value::Exp(e) => 1 + nest_depth(&e.scale_exp).max(nest_depth(&e.ratio_exp)),
        Value::SurdExp(s) => 1 + nest_depth(&s.exp),
        Value::Log(l) => match l.as_ref() {
            Log::Rat(r) => {
                let base_d = match &r.base {
                    LogBase::Alg(x) => nest_depth(x),
                    _ => 0,
                };
                1 + nest_depth(&r.arg_num)
                    .max(nest_depth(&r.arg_den))
                    .max(base_d)
            }
            Log::Prod(_) => MAX_NEST_DEPTH + 1,
        },
        _ => MAX_NEST_DEPTH + 1,
    }
}

pub(in crate::real::expression) fn is_exp_operand(v: &Value) -> bool {
    is_algebraic(v)
        || (matches!(v, Value::Exp(_) | Value::SurdExp(_))
            || matches!(v, Value::Log(l) if matches!(l.as_ref(), Log::Rat(_))))
            && nest_depth(v) < MAX_NEST_DEPTH
}

pub(in crate::real::expression) fn is_log_operand(v: &Value) -> bool {
    is_exp_operand(v)
}

pub(in crate::real::expression) fn const_alg(q: Q, line: &dyn SignDomain) -> Value {
    Value::Scalar(Scalar::new(constant(q), line))
}

pub(super) fn zero_alg(line: &dyn SignDomain) -> Value {
    const_alg(Q::zero(), line)
}

pub(in crate::real::expression) fn alg_defined_mask(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    m.pay(line.len(), line.len())?;
    match v {
        Value::Scalar(s) if s.form == Form::PLAIN => {
            let mut valid = s.valid.clone();
            restrict(&mut valid, &line.signs(&s.q, m)?);
            Ok(valid)
        }
        Value::Scalar(s) => Ok(s.signs(line, m)?.into_iter().map(|x| x.is_some()).collect()),
        Value::SameBase(sb) => sb.defined_mask(line, m),
        Value::Radical(r) => Ok(r.scale.iter().map(|&s| s != 0).collect()),
        Value::Exp(e) => e.defined_mask(line, m),
        Value::SurdExp(s) => s.defined_mask(line, m),
        Value::Log(l) => l.defined_mask(line, m),
        _ => Err(CertError::UnsupportedOperator),
    }
}

pub(in crate::real::expression) fn intersect_valid(
    a: &[bool],
    b: &[bool],
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    if a.len() != b.len() {
        return Err(CertError::CompletenessUnproved);
    }
    m.pay(a.len(), a.len())?;
    Ok(a.iter().zip(b).map(|(&x, &y)| x && y).collect())
}

pub(in crate::real::expression) fn strict_const(v: &Value, m: &mut Meter<'_>) -> Result<Option<Q>> {
    let Value::Scalar(s) = v else {
        return Ok(None);
    };
    if s.form != Form::PLAIN || s.p.len() > 1 || s.q.len() != 1 || s.valid.iter().any(|ok| !*ok) {
        return Ok(None);
    }
    Ok(Some(s.constant(m)?))
}

pub(in crate::real::expression) fn plain_const_with_mask(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Vec<bool>)>> {
    let Value::Scalar(s) = v else {
        return Ok(None);
    };
    if s.form != Form::PLAIN || s.q.is_empty() {
        return Ok(None);
    }
    let valid = alg_defined_mask(v, line, m)?;
    let (p, q) = if s.p.is_empty() {
        (vec![], vec![Q::one()])
    } else {
        reduce(&s.p, &s.q, m)?
    };
    if p.len() > 1 || q.len() != 1 {
        return Ok(None);
    }
    let val = p
        .first()
        .cloned()
        .unwrap_or_else(Q::zero)
        .checked_div(&q[0], m.bits())?;
    Ok(Some((val, valid)))
}

pub(in crate::real::expression) fn alg_binary(
    op: Op,
    a: &Value,
    b: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if matches!(a, Value::Log(_)) || matches!(b, Value::Log(_)) {
        return super::super::logarithm::Log::binary(op, a, Some(b), line, m);
    }
    Value::arithmetic(op, &[a, b], line, m)
}

pub(in crate::real::expression) fn alg_scale(
    v: &Value,
    k: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if *k == Q::one() {
        return copy_alg(v, m);
    }
    let c = const_alg(k.clone(), line);
    alg_binary(Op::Multiply, &c, v, line, m)
}

pub(super) fn alg_add_const(
    v: &Value,
    c: &Q,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if c.is_zero() {
        return copy_alg(v, m);
    }
    let k = const_alg(c.clone(), line);
    alg_binary(Op::Add, v, &k, line, m)
}

fn floor_i64(q: &Q, bits: u64) -> Result<Option<i64>> {
    let Ok((p, d)) = q.exponent() else {
        return Ok(None);
    };
    let d_i64 = i64::from(d);
    let n = p.div_euclid(d_i64);
    let lo = Q::from_pair(n, 1, bits)?;
    let hi = Q::from_pair(n.saturating_add(1), 1, bits)?;
    Ok((*q >= lo && *q < hi).then_some(n))
}

/// Splits integer floor shift `n = floor(c_0)` from a nonconstant polynomial `Scalar`
/// or a `SameBase` with constant zero-branch value.
pub(super) fn split_floor_shift(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<(Value, i64)> {
    if let Value::SameBase(sb) = v
        && let Some(z) = &sb.zero
        && let Some(n) = floor_i64(z, m.bits())?
        && n != 0
        && n.unsigned_abs() <= MAX_SHIFT as u64
    {
        let shift = Q::from_pair(-n, 1, m.bits())?;
        return Ok((alg_add_const(v, &shift, line, m)?, n));
    }
    if let Value::Exp(e) = v
        && e.scale_base == Q::one()
        && e.den.len() == 1
        && e.den[0] == Q::one()
        && e.num.len() > 1
        && let Some(n) = floor_i64(&e.num[0], m.bits())?
        && n != 0
        && n.unsigned_abs() <= MAX_SHIFT as u64
    {
        let shift = Q::from_pair(-n, 1, m.bits())?;
        return Ok((alg_add_const(v, &shift, line, m)?, n));
    }
    let Value::Scalar(s) = v else {
        return Ok((copy_alg(v, m)?, 0));
    };
    if s.form != Form::PLAIN || s.p.is_empty() || s.q.is_empty() {
        return Ok((copy_alg(v, m)?, 0));
    }
    let (p, q) = reduce(&s.p, &s.q, m)?;
    if q.len() != 1 || p.len() <= 1 {
        return Ok((copy_alg(v, m)?, 0));
    }
    let c0 = p[0].checked_div(&q[0], m.bits())?;
    let Some(n) = floor_i64(&c0, m.bits())? else {
        return Ok((copy_alg(v, m)?, 0));
    };
    if n == 0 || n.unsigned_abs() > MAX_SHIFT as u64 {
        return Ok((copy_alg(v, m)?, 0));
    }
    let shift = Q::from_pair(-n, 1, m.bits())?;
    let shifted = alg_add_const(v, &shift, line, m)?;
    Ok((shifted, n))
}

fn coeff(p: &[Q], i: usize) -> Q {
    p.get(i).cloned().unwrap_or_else(Q::zero)
}

fn rational_affine(s1: &Scalar, s2: &Scalar, m: &mut Meter<'_>) -> Result<Option<(Q, Q)>> {
    if s1.form != Form::PLAIN || s2.form != Form::PLAIN || s1.q.is_empty() || s2.q.is_empty() {
        return Ok(None);
    }
    let (p1, q1) = if s1.p.is_empty() {
        (vec![], vec![Q::one()])
    } else {
        reduce(&s1.p, &s1.q, m)?
    };
    let (p2, q2) = if s2.p.is_empty() {
        (vec![], vec![Q::one()])
    } else {
        reduce(&s2.p, &s2.q, m)?
    };
    if q1 != q2 {
        return Ok(None);
    }
    let bits = m.bits();
    let max_d = poly_deg(&p1).max(poly_deg(&q1)).max(poly_deg(&p2));
    let i0 = poly_deg(&q1);
    let (p1_0, p2_0) = (coeff(&p1, i0), coeff(&p2, i0));
    let mut pivot = None;
    for j in 0..=max_d {
        if j == i0 {
            continue;
        }
        m.pay(1, 0)?;
        let qj = coeff(&q1, j);
        let delta = coeff(&p1, j).checked_sub(&p1_0.checked_mul(&qj, bits)?, bits)?;
        if !delta.is_zero() {
            pivot = Some((j, qj, delta));
            break;
        }
    }
    let Some((j, qj, delta)) = pivot else {
        return Ok(None);
    };
    let alpha = coeff(&p2, j)
        .checked_sub(&p2_0.checked_mul(&qj, bits)?, bits)?
        .checked_div(&delta, bits)?;
    if alpha.is_zero() {
        return Ok(None);
    }
    let beta = p2_0.checked_sub(&alpha.checked_mul(&p1_0, bits)?, bits)?;
    let lhs = poly_q::poly_scale(&alpha, &p1, bits)?;
    let rhs = poly_q::poly_scale(&beta, &q1, bits)?;
    let expected: P = m.combine(&lhs, &rhs, false)?;
    Ok((expected == p2).then_some((alpha, beta)))
}

/// Checks and independently proves `f2 == alpha * f1 + beta` on their common domain.
pub(super) fn affine_relation(
    f1: &Value,
    f2: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Q)>> {
    if let (Value::Scalar(s1), Value::Scalar(s2)) = (f1, f2)
        && s1.form == Form::PLAIN
        && s2.form == Form::PLAIN
    {
        let Some((a, beta)) = rational_affine(s1, s2, m)? else {
            return Ok(None);
        };
        let Ok((u, v)) = a.exponent() else {
            return Ok(None);
        };
        if u.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) || v > MAX_ALIGN_SCALE {
            return Ok(None);
        }
        return Ok(Some((a, beta)));
    }
    let bits = m.bits();
    for (num, den) in [
        (1, 1),
        (-1, 1),
        (2, 1),
        (-2, 1),
        (1, 2),
        (-1, 2),
        (3, 1),
        (-3, 1),
        (1, 3),
        (-1, 3),
    ] {
        let alpha = Q::from_pair(num, den, bits)?;
        let Ok(scaled) = alg_scale(f1, &alpha, line, m) else {
            continue;
        };
        let Ok(diff) = alg_binary(Op::Subtract, f2, &scaled, line, m) else {
            continue;
        };
        if let Some(beta) = alg_constant_value(&diff, line, m)? {
            return Ok(Some((alpha, beta)));
        }
    }
    Ok(None)
}

/// Independently checks structurally whether `v` equals a single constant rational `c`
/// on its defined domain without requiring auxiliary cuts in `line`.
pub(in crate::real::expression) fn alg_constant_value(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    match v {
        Value::Scalar(_) => Ok(plain_const_with_mask(v, line, m)?.map(|(c, _)| c)),
        Value::SameBase(sb) => sb.constant_rational(m),
        Value::Radical(r) => r.constant_rational(m),
        Value::Exp(e)
            if e.scale_base == Q::one()
                && e.num.len() <= 1
                && e.den.len() == 1
                && !e.den[0].is_zero() =>
        {
            let num = e.num.first().cloned().unwrap_or_else(Q::zero);
            Ok(Some(num.checked_div(&e.den[0], m.bits())?))
        }
        Value::SurdExp(s) if s.num.len() <= 1 && s.den.len() == 1 && !s.den[0].is_zero() => {
            let num = s.num.first().cloned().unwrap_or_else(Q::zero);
            Ok(Some(num.checked_div(&s.den[0], m.bits())?))
        }
        Value::Log(l) => match l.as_ref() {
            Log::Rat(r) if r.num.len() <= 1 && r.den.len() == 1 && !r.den[0].is_zero() => {
                let num = r.num.first().cloned().unwrap_or_else(Q::zero);
                Ok(Some(num.checked_div(&r.den[0], m.bits())?))
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

pub(super) fn positive_mask(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    m.pay(line.len(), line.len())?;
    Ok(v.signs(line, m)?
        .into_iter()
        .map(|s| s == Some(1))
        .collect())
}

pub(in crate::real::expression) fn is_same_value(
    a: &Value,
    b: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let Ok(diff) = alg_binary(Op::Subtract, a, b, line, m) else {
        return Ok(false);
    };
    Ok(alg_constant_value(&diff, line, m)?.is_some_and(|c| c.is_zero()))
}

pub(super) fn is_identically_zero(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    Ok(alg_constant_value(v, line, m)?.is_some_and(|c| c.is_zero()))
}

pub(in crate::real::expression) fn value_defined(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    match v {
        Value::Exp(e) => e.defined_mask(line, m),
        Value::SurdExp(s) => s.defined_mask(line, m),
        Value::VarExp(v) => v.defined_mask(m),
        Value::Factored(f) => f.defined_mask(line, m),
        Value::LinCombo(lc) => lc.defined_mask(m),
        Value::TransRad(tr) => tr.defined_mask(m),
        Value::Log(l) => l.defined_mask(line, m),
        _ if is_algebraic(v) => alg_defined_mask(v, line, m),
        _ => Ok(v.signs(line, m)?.into_iter().map(|s| s.is_some()).collect()),
    }
}

pub(in crate::real::expression) fn try_arithmetic(
    op: Op,
    args: &[&Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if let Some(out) = super::super::trans_rad::try_arithmetic(op, args, line, m)? {
        return Ok(Some(out));
    }
    let is_exp = |v: &Value| {
        matches!(
            v,
            Value::Exp(_) | Value::SurdExp(_) | Value::VarExp(_) | Value::Factored(_)
        )
    };
    let out = match (op, args) {
        (Op::Negate, [Value::Exp(x)]) => Value::Exp(Box::new(x.duplicate(m)?.negate())),
        (Op::Negate, [Value::SurdExp(x)]) => Value::SurdExp(Box::new(x.duplicate(m)?.negate())),
        (Op::Negate, [x @ Value::VarExp(_)]) => {
            Value::Factored(Box::new(super::Factored::from_value(x, line, m)?.negate()))
        }
        (Op::Negate, [Value::Factored(x)]) => Value::Factored(Box::new(x.duplicate(m)?.negate())),
        (Op::Negate, [Value::LinCombo(x)]) => {
            Value::LinCombo(Box::new(x.duplicate(m)?.negate(line, m)?))
        }
        (Op::Sqrt, [x]) if is_exp(x) => {
            let half = const_alg(Q::from_pair(1, 2, m.bits())?, line);
            super::Exp::from_power(x, &half, line, m)?
        }
        (Op::Root, [n, x]) if is_exp(x) => {
            let (p, q) = strict_const(n, m)?
                .ok_or(CertError::UnsupportedOperator)?
                .exponent()?;
            if q != 1 || p <= 0 {
                return Err(CertError::UnsupportedOperator);
            }
            let frac = const_alg(Q::from_pair(1, p, m.bits())?, line);
            super::Exp::from_power(x, &frac, line, m)?
        }
        (Op::Power, [Value::Log(l), n]) => log_power(l, n, line, m)?,
        (Op::Power, [x, n]) if is_exp(x) || strict_const(n, m)?.is_none() => {
            super::Exp::from_power(x, n, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::LinCombo(_)) || matches!(y, Value::LinCombo(_)) =>
        {
            super::LinCombo::combine(op, x, y, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::VarExp(_)) || matches!(y, Value::VarExp(_)) =>
        {
            super::VarExp::combine(op, x, y, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::SurdExp(_)) || matches!(y, Value::SurdExp(_)) =>
        {
            super::SurdExp::combine(op, x, y, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y]) if is_exp(x) || is_exp(y) => {
            super::Exp::combine(op, x, y, line, m)?
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn log_power(l: &Log, n: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    let (c, n_mask) = plain_const_with_mask(n, line, m)?.ok_or(CertError::UnsupportedOperator)?;
    let (p, q) = c.exponent()?;
    if q == 1 {
        let mut out = l.int_power(p, m)?;
        out.apply_mask(&n_mask, m)?;
        return Ok(Value::Log(Box::new(out)));
    }
    if let Log::Rat(lr) = l {
        let mut out = super::super::trans_rad::TransRad::from_log_power(lr, p, q, line, m)?;
        out.apply_mask(&n_mask);
        return Ok(Value::TransRad(Box::new(out)));
    }
    Err(CertError::UnsupportedOperator)
}
