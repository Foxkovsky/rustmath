//! Independent algebraic alignment and polynomial composition for logarithmic
//! rational replay.
use super::super::super::arithmetic::{P, constant};
use super::super::{CertError, Form, Meter, Op, Q, Result, Scalar, SignDomain, Value};
use crate::poly_q;

pub(super) const MAX_DEGREE: usize = 16;
const MAX_ARG_POWER: u32 = 8;

pub(super) fn copy_algebraic(x: &Value, m: &mut Meter<'_>) -> Result<Value> {
    match x {
        Value::Scalar(s) => Ok(Value::Scalar(s.duplicate(m)?)),
        Value::SameBase(sb) => Ok(Value::SameBase(Box::new(sb.duplicate(m)?))),
        Value::Radical(r) => Ok(Value::Radical(Box::new(r.duplicate(m)?))),
        _ => Err(CertError::UnsupportedOperator),
    }
}

pub(super) fn same_algebraic(a: &Value, b: &Value, m: &mut Meter<'_>) -> Result<bool> {
    match (a, b) {
        (Value::Scalar(x), Value::Scalar(y)) => {
            Ok(x.form == y.form && m.product(&x.p, &y.q)? == m.product(&x.q, &y.p)?)
        }
        (Value::SameBase(x), Value::SameBase(y)) => Ok(x == y),
        (Value::Radical(x), Value::Radical(y)) => Ok(x == y),
        _ => Ok(false),
    }
}

pub(super) fn plain_constant_raw(x: &Value, m: &mut Meter<'_>) -> Result<Option<Q>> {
    let Value::Scalar(s) = x else {
        return Ok(None);
    };
    if s.form != Form::PLAIN || s.p.len() > 1 || s.q.len() != 1 {
        return Ok(None);
    }
    let val =
        s.p.first()
            .cloned()
            .unwrap_or_else(Q::zero)
            .checked_div(&s.q[0], m.bits())?;
    Ok(Some(val))
}

pub(super) fn value_valid_mask(
    x: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    match x {
        Value::Scalar(s) if s.form == Form::PLAIN => {
            let mut valid = s.valid.clone();
            s.require_defined(&mut valid, line, m)?;
            Ok(valid)
        }
        Value::SameBase(sb) => sb.defined_mask(line, m),
        Value::Radical(r) => Ok(r.scale.iter().map(|&sc| sc != 0).collect()),
        Value::Log(l) => Ok(l.domain().collect()),
        _ => Ok(x.signs(line, m)?.into_iter().map(|s| s.is_some()).collect()),
    }
}

pub(super) fn intersect_mask(dst: &mut [bool], src: &[bool]) {
    for (a, &b) in dst.iter_mut().zip(src) {
        *a &= b;
    }
}

pub(super) fn one(line: &dyn SignDomain) -> Value {
    Value::Scalar(Scalar::new(constant(Q::one()), line))
}

pub(super) fn power_val(
    x: &Value,
    n: i64,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    let v = Value::Scalar(Scalar::new(constant(Q::from_pair(n, 1, m.bits())?), line));
    Value::arithmetic(Op::Power, &[x, &v], line, m)
}

pub(super) fn factor_signs(
    x: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<Option<i8>>> {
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

pub(super) fn ratio(x: &Value, y: &Value, m: &mut Meter<'_>) -> Result<Option<Q>> {
    match (x, y) {
        (Value::Scalar(a), Value::Scalar(b)) => {
            if a.form == b.form && m.product(&a.p, &b.q)? == m.product(&a.q, &b.p)? {
                return Ok(Some(Q::one()));
            }
            let (Some(l), Some(r)) = (plain_constant_raw(x, m)?, plain_constant_raw(y, m)?) else {
                return Ok(None);
            };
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

pub(super) fn ratio_opt(
    a: Option<&Value>,
    b: Option<&Value>,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    match (a, b) {
        (None, None) => Ok(Some(Q::one())),
        (Some(x), Some(y)) => ratio(x, y, m),
        _ => Ok(None),
    }
}

fn poly_const_ratio(lhs: &[Q], rhs: &[Q], m: &mut Meter<'_>) -> Result<Option<Q>> {
    if lhs.is_empty() || rhs.is_empty() || lhs.len() != rhs.len() {
        return Ok(None);
    }
    let (Some(la), Some(ld)) = (lhs.last(), rhs.last()) else {
        return Ok(None);
    };
    let c = la.checked_div(ld, m.bits())?;
    Ok((lhs == poly_q::poly_scale(&c, rhs, m.bits())?).then_some(c))
}

fn power_relation(x: &Value, y: &Value, m: &mut Meter<'_>) -> Result<Option<(Q, i32)>> {
    if same_algebraic(x, y, m)? {
        return Ok(Some((Q::one(), 1)));
    }
    let (Value::Scalar(sx), Value::Scalar(sy)) = (x, y) else {
        return Ok(None);
    };
    if sx.form != Form::PLAIN || sy.form != Form::PLAIN || (sy.p.len() <= 1 && sy.q.len() == 1) {
        return Ok(None);
    }
    for deg in 1..=MAX_ARG_POWER {
        m.pay(1, 0)?;
        let yp_n = m.power(&sy.p, deg)?;
        let yp_d = m.power(&sy.q, deg)?;
        let l1 = m.product(&sx.p, &yp_d)?;
        let r1 = m.product(&yp_n, &sx.q)?;
        if let Some(c) = poly_const_ratio(&l1, &r1, m)?
            && c.sign_i8() == 1
        {
            return Ok(Some((c, deg as i32)));
        }
        let l2 = m.product(&sx.p, &yp_n)?;
        let r2 = m.product(&yp_d, &sx.q)?;
        if let Some(c) = poly_const_ratio(&l2, &r2, m)?
            && c.sign_i8() == 1
        {
            return Ok(Some((c, -(deg as i32))));
        }
    }
    Ok(None)
}

fn const_log(
    c: &Q,
    base: Option<&Value>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    if *c == Q::one() {
        return Ok(Some(Q::zero()));
    }
    let Some(base_val) = base else {
        return Ok(None);
    };
    let cv = Value::Scalar(Scalar::new(constant(c.clone()), line));
    ratio(&cv, base_val, m)
}

pub(super) fn express_atom_in_template(
    arg: &Value,
    base: Option<&Value>,
    tpl_arg: &Value,
    tpl_base: Option<&Value>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(P, P)>> {
    let bits = m.bits();
    if let Some(kb) = ratio_opt(base, tpl_base, m)? {
        if let Some((c, deg)) = power_relation(arg, tpl_arg, m)?
            && let Some(s) = const_log(&c, tpl_base, line, m)?
        {
            let slope = Q::from_pair(i64::from(deg), 1, bits)?.checked_div(&kb, bits)?;
            let shift = s.checked_div(&kb, bits)?;
            return Ok(Some((
                poly_q::trim_zeros(vec![shift, slope]),
                vec![Q::one()],
            )));
        }
        if let Some((c, deg)) = power_relation(tpl_arg, arg, m)?
            && let Some(s) = const_log(&c, tpl_base, line, m)?
        {
            let denom = Q::from_pair(i64::from(deg), 1, bits)?.checked_mul(&kb, bits)?;
            let slope = Q::one().checked_div(&denom, bits)?;
            let shift = s.neg().checked_div(&denom, bits)?;
            return Ok(Some((
                poly_q::trim_zeros(vec![shift, slope]),
                vec![Q::one()],
            )));
        }
    }
    if let (Some(b_cur), Some(b_tpl)) = (base, tpl_base)
        && let Some(ka) = ratio(arg, b_tpl, m)?
    {
        if let Some((c, deg)) = power_relation(b_cur, tpl_arg, m)?
            && let Some(s) = const_log(&c, Some(b_tpl), line, m)?
        {
            let den = poly_q::trim_zeros(vec![s, Q::from_pair(i64::from(deg), 1, bits)?]);
            return Ok(Some((constant(ka), den)));
        }
        if let Some((c, deg)) = power_relation(tpl_arg, b_cur, m)?
            && let Some(s) = const_log(&c, Some(b_tpl), line, m)?
        {
            let num = constant(ka.checked_mul(&Q::from_pair(i64::from(deg), 1, bits)?, bits)?);
            let den = poly_q::trim_zeros(vec![s.neg(), Q::one()]);
            return Ok(Some((num, den)));
        }
    }
    Ok(None)
}

pub(super) fn compose_poly(p: &[Q], sub_n: &[Q], sub_d: &[Q], m: &mut Meter<'_>) -> Result<(P, P)> {
    if p.is_empty() {
        return Ok((vec![], vec![Q::one()]));
    }
    let deg = p.len() - 1;
    if deg > MAX_DEGREE {
        return Err(CertError::UnsupportedOperator);
    }
    let mut num = vec![];
    for (i, c) in p.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let pn = m.power(sub_n, i as u32)?;
        let pd = m.power(sub_d, (deg - i) as u32)?;
        let term = poly_q::poly_scale(c, &m.product(&pn, &pd)?, m.bits())?;
        num = m.combine(&num, &term, false)?;
    }
    let den = m.power(sub_d, deg as u32)?;
    Ok((num, den))
}
