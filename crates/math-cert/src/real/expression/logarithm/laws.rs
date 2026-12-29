//! Universal logarithmic laws in `math-cert`: surd-base logarithms (`LogBase::Surd`),
//! reciprocal base-argument alignment and reciprocal sums, and change-of-base quotients.
use super::super::super::arithmetic::constant;
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg, intersect_valid,
};
use super::super::exp::factored::Factored;
use super::super::exp::poly::{primitive_base, rat_pow_checked};
use super::super::exp::surd_base::QuadBase;
use super::super::exp::surd_extract::{BaseExtract, extract_base, extract_const_in_field};
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};
use super::align_base::{alg_quotient, apply_reciprocal_subst, match_power_pair};
use super::poly::reduced_rat;
use super::rat::{ConstBaseKind, LogBase, LogRat, base_valid_mask, classify_const_base};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

const MAX_SURD_LOG_POW: i64 = 6;
const MAX_SURD_LOG_DEN: u32 = 4;
const MAX_COB_POW: usize = 4;

fn surd_exact_log(
    qb: &QuadBase,
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<i64>> {
    if alg_constant_value(v, line, m)?.is_some_and(|c| c == Q::one()) {
        return Ok(Some(0));
    }
    let Some((a, b, d)) = extract_const_in_field(v, m)? else {
        return Ok(None);
    };
    if d != qb.d {
        return Ok(None);
    }
    for k in -MAX_SURD_LOG_POW..=MAX_SURD_LOG_POW {
        if k != 0 && qb.pow_int(k, m)? == (a.clone(), b.clone()) {
            return Ok(Some(k));
        }
    }
    Ok(None)
}

fn read_surd_quad_base(
    arg: &Value,
    raw_qb: QuadBase,
    p_ext: i64,
    q_ext: u32,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let bits = m.bits();
    let Some((qb, mult)) = raw_qb.canonicalize(bits)? else {
        return Ok(None);
    };
    let Some(raw_p) = p_ext.checked_mul(mult).filter(|&p| p != 0) else {
        return Ok(None);
    };
    let g = raw_p.unsigned_abs().gcd(u64::from(q_ext));
    let pb = raw_p / i64::try_from(g).unwrap_or(1);
    let qb_den = q_ext / u32::try_from(g).unwrap_or(1);
    if let Some(k) = surd_exact_log(&qb, arg, line, m)? {
        let n = k
            .checked_mul(i64::from(qb_den))
            .ok_or(CertError::UnsupportedOperator)?;
        return Ok(Some(Value::Scalar(Scalar::checked(
            constant(reduced_rat(n, pb, bits)?),
            vec![Q::one()],
            valid,
        ))));
    }
    let slope = reduced_rat(i64::from(qb_den), pb, bits)?;
    Ok(Some(LogRat::atom(
        LogBase::Surd(qb),
        copy_alg(arg, m)?,
        vec![Q::zero(), slope],
        vec![Q::one()],
        Vec::new(),
        valid,
        line,
    )))
}

pub(super) fn read_surd_base(
    arg: &Value,
    base_val: &Value,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Some(ext) = extract_base(base_val, m)? else {
        return Ok(None);
    };
    match ext {
        BaseExtract::RatRoot(r, qr) => {
            let Some((prim, k)) = primitive_base(&r, m)? else {
                return Ok(None);
            };
            let g = k.unsigned_abs().gcd(u64::from(qr));
            let p = k / i64::try_from(g).unwrap_or(1);
            let q = qr / u32::try_from(g).unwrap_or(1);
            Ok(Some(LogRat::read_prim_base(
                arg, &prim, p, q, valid, line, m,
            )?))
        }
        BaseExtract::Surd(raw_qb, p_ext, q_ext) => {
            read_surd_quad_base(arg, raw_qb, p_ext, q_ext, valid, line, m)
        }
    }
}

pub(super) fn try_collapse_surd_merge(
    lr: LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<LogRat> {
    let LogBase::Surd(qb) = &lr.base else {
        return Ok(lr);
    };
    let Some((a1, c0)) = lr.linear_parts() else {
        return Ok(lr);
    };
    let Some(arg) = alg_quotient(&lr.arg_num, &lr.arg_den, line, m)? else {
        return Ok(lr);
    };
    let Some(k) = surd_exact_log(qb, &arg, line, m)? else {
        return Ok(lr);
    };
    let bits = m.bits();
    let kq = Q::from_pair(k, 1, bits)?;
    let val = c0.checked_add(&a1.checked_mul(&kq, bits)?, bits)?;
    lr.constant_like(val, lr.valid.clone(), m)
}

pub(super) fn eval_surd_level_compare(
    qb: &QuadBase,
    lhs: &Value,
    den_q: &Value,
    p: i64,
    q: u32,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    if p.unsigned_abs() > MAX_SURD_LOG_POW as u64 || q > MAX_SURD_LOG_DEN {
        return Err(CertError::UnsupportedOperator);
    }
    let bits = m.bits();
    let (u, v) = qb.pow_int(p, m)?;
    let d_val = const_alg(Q::from_pair(qb.d, 1, bits)?, line);
    let half = const_alg(Q::from_pair(1, 2, bits)?, line);
    let rad_d = Value::arithmetic(Op::Power, &[&d_val, &half], line, m)?;
    let v_rad = alg_scale(&rad_d, &v, line, m)?;
    let surd_val = alg_binary(Op::Add, &const_alg(u, line), &v_rad, line, m)?;
    let ratio = alg_binary(Op::Divide, lhs, den_q, line, m)?;
    ratio.compare(&surd_val, line, m)
}

fn is_pure_t_poly(p: &[Q]) -> bool {
    p.len() == 2 && p[0].is_zero() && !p[1].is_zero()
}

pub(super) fn try_align_surd_or_recip(
    lhs: &mut LogRat,
    rhs: &mut LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if let (LogBase::Surd(b1), LogBase::Surd(b2)) = (&lhs.base, &rhs.base) {
        let Some((b0, k1, k2)) = b1.align_bases(b2, m)? else {
            return Ok(false);
        };
        if k1 <= 0 || k2 <= 0 {
            return Ok(false);
        }
        let ok = lhs.apply_affine_subst(1, 0, k1 as u32, m)?
            && rhs.apply_affine_subst(1, 0, k2 as u32, m)?;
        if !ok {
            return Ok(false);
        }
        lhs.base = LogBase::Surd(b0.clone());
        rhs.base = LogBase::Surd(b0);
        return Ok(true);
    }
    let (LogBase::Prim(r1), LogBase::Prim(r2)) = (&lhs.base, &rhs.base) else {
        return Ok(false);
    };
    let has_zero_pole =
        lhs.den.len() > 1 && rhs.den.len() > 1 && (lhs.den[0].is_zero() || rhs.den[0].is_zero());
    if r1 == r2 || !has_zero_pole {
        return Ok(false);
    }
    let (r1, r2) = (r1.clone(), r2.clone());
    let (Some(a1), Some(a2)) = (
        alg_quotient(&lhs.arg_num, &lhs.arg_den, line, m)?,
        alg_quotient(&rhs.arg_num, &rhs.arg_den, line, m)?,
    ) else {
        return Ok(false);
    };
    let Some((p, q)) = match_power_pair(&a1, &a2, line, m)? else {
        return Ok(false);
    };
    let (m1, m2) = (
        base_valid_mask(&a1, line, m)?,
        base_valid_mask(&a2, line, m)?,
    );
    lhs.valid = intersect_valid(&lhs.valid, &m1, m)?;
    rhs.valid = intersect_valid(&rhs.valid, &m2, m)?;
    if !apply_reciprocal_subst(lhs, 1, 1, false, m)?
        || !apply_reciprocal_subst(rhs, p, i64::from(q), false, m)?
    {
        return Ok(false);
    }
    lhs.base = LogBase::Alg(Box::new(copy_alg(&a1, m)?));
    *lhs.arg_num = const_alg(r1, line);
    *lhs.arg_den = const_alg(Q::one(), line);
    rhs.base = LogBase::Alg(Box::new(a1));
    *rhs.arg_num = const_alg(r2, line);
    *rhs.arg_den = const_alg(Q::one(), line);
    Ok(true)
}

fn monomial_part(poly: &[Q]) -> Option<(usize, Q)> {
    let deg = poly.len().checked_sub(1)?;
    if deg == 0 || deg > MAX_COB_POW || poly[deg].is_zero() {
        return None;
    }
    if poly[..deg].iter().any(|c| !c.is_zero()) {
        return None;
    }
    Some((deg, poly[deg].clone()))
}

pub(super) fn try_change_of_base_div(
    lhs: &LogRat,
    rhs: &LogRat,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRat>> {
    if !lhs.guards.is_empty()
        || !rhs.guards.is_empty()
        || lhs.den.len() != 1
        || rhs.den.len() != 1
        || lhs.den[0].is_zero()
        || rhs.den[0].is_zero()
    {
        return Ok(None);
    }
    let (Some((k1, c1_raw)), Some((k2, c2_raw))) =
        (monomial_part(&lhs.num), monomial_part(&rhs.num))
    else {
        return Ok(None);
    };
    if k1 != k2 {
        return Ok(None);
    }
    let (Some(u), Some(b_val)) = (
        alg_quotient(&lhs.arg_num, &lhs.arg_den, line, m)?,
        alg_quotient(&rhs.arg_num, &rhs.arg_den, line, m)?,
    ) else {
        return Ok(None);
    };
    let b_ok = base_valid_mask(&b_val, line, m)?;
    let valid = intersect_valid(&valid, &b_ok, m)?;
    if valid.iter().all(|ok| !*ok) {
        return Ok(Some(LogRat::invalid_atom(line)));
    }
    let bits = m.bits();
    let c1 = c1_raw.checked_div(&lhs.den[0], bits)?;
    let c2 = c2_raw.checked_div(&rhs.den[0], bits)?;
    let scale = c1.checked_div(&c2, bits)?;
    let Ok(val) = LogRat::read_value(&u, Some(&b_val), line, m) else {
        return Ok(None);
    };
    if let Value::Log(lg) = &val
        && let super::Log::Rat(lr) = lg.as_ref()
    {
        let mut out = lr.duplicate(m)?.int_power(k1 as i64, m)?;
        out.num = poly_q::poly_scale(&scale, &out.num, bits)?;
        out.valid = intersect_valid(&out.valid, &valid, m)?;
        return Ok(Some(out.normalize(m)?));
    }
    if let Some(c) = alg_constant_value(&val, line, m)?
        && let Some(cp) = rat_pow_checked(&c, k1 as i64, m)?
    {
        let res = scale.checked_mul(&cp, bits)?;
        return Ok(Some(lhs.constant_like(res, valid, m)?));
    }
    Ok(None)
}

fn pure_recip_coeff(lr: &LogRat, bits: u64) -> Result<Option<Q>> {
    let guards_ok = lr.guards.is_empty() || (lr.guards.len() == 1 && is_pure_t_poly(&lr.guards[0]));
    if !guards_ok || lr.num.len() != 1 || lr.num[0].is_zero() || !is_pure_t_poly(&lr.den) {
        return Ok(None);
    }
    Ok(Some(lr.num[0].checked_div(&lr.den[1], bits)?))
}

fn scaled_unit_log(lr: &LogRat, coeff: Q, m: &mut Meter<'_>) -> Result<LogRat> {
    Ok(LogRat {
        base: lr.base.duplicate(m)?,
        arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
        arg_den: Box::new(copy_alg(&lr.arg_den, m)?),
        num: vec![Q::zero(), coeff],
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: lr.valid.clone(),
    })
}

fn as_recip_log(
    lr: &LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(LogRat, Q)>> {
    let bits = m.bits();
    if let Some(c) = pure_recip_coeff(lr, bits)? {
        return Ok(Some((scaled_unit_log(lr, Q::one(), m)?, c)));
    }
    let (LogBase::Alg(alg_base), Some((a1, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if !c0.is_zero() || a1.is_zero() {
        return Ok(None);
    }
    let Some(arg) = alg_quotient(&lr.arg_num, &lr.arg_den, line, m)? else {
        return Ok(None);
    };
    let ConstBaseKind::PrimPower(r, p, q) = classify_const_base(&arg, m)? else {
        return Ok(None);
    };
    if p == 0 {
        return Ok(None);
    }
    let coeff = a1.checked_mul(&reduced_rat(p, i64::from(q), bits)?, bits)?;
    let unit = LogRat {
        base: LogBase::Prim(r),
        arg_num: Box::new(copy_alg(alg_base, m)?),
        arg_den: Box::new(const_alg(Q::one(), line)),
        num: vec![Q::zero(), Q::one()],
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: lr.valid.clone(),
    };
    Ok(Some((unit, coeff)))
}

/// Combines `c1/L1 +/- c2/L2 = (c1*L2 +/- c2*L1) / (L1*L2)` for same-base
/// reciprocal logarithms (including `c * log_A(r^{p/q}) = (c*p/q)/log_r(A)`)
/// while keeping both denominator poles `L1 != 0, L2 != 0`.
pub(super) fn try_reciprocal_sum(
    op: Op,
    l: &Value,
    r: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if !matches!(op, Op::Add | Op::Subtract) {
        return Ok(None);
    }
    let (Value::Log(la), Value::Log(ld)) = (l, r) else {
        return Ok(None);
    };
    let (super::Log::Rat(ra), super::Log::Rat(rd)) = (la.as_ref(), ld.as_ref()) else {
        return Ok(None);
    };
    let (Some((u1, c1)), Some((u2, c2))) = (as_recip_log(ra, line, m)?, as_recip_log(rd, line, m)?)
    else {
        return Ok(None);
    };
    if !u1.base.same(&u2.base, line, m)? {
        return Ok(None);
    }
    let (c1_l2, c2_l1) = (scaled_unit_log(&u2, c1, m)?, scaled_unit_log(&u1, c2, m)?);
    let Some(num_log) = LogRat::combine_two(op, &c1_l2, &c2_l1, line, m)? else {
        return Ok(None);
    };
    let l1_val = Value::Log(Box::new(super::Log::Rat(u1)));
    let l2_val = Value::Log(Box::new(super::Log::Rat(u2)));
    let num_val = Value::Log(Box::new(super::Log::Rat(num_log)));
    let step1 = Value::Factored(Box::new(Factored::combine(
        Op::Divide,
        &num_val,
        &l1_val,
        line,
        m,
    )?));
    Ok(Some(Value::Factored(Box::new(Factored::combine(
        Op::Divide,
        &step1,
        &l2_val,
        line,
        m,
    )?))))
}
