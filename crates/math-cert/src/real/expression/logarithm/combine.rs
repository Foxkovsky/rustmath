//! Independent affine argument alignment, linear sum merging, and rational
//! binary combination for `LogRat` in `math-cert`.
use super::super::exp::alg::{
    alg_binary, alg_constant_value, intersect_valid, plain_const_with_mask,
};
use super::super::exp::poly::{exact_log_int, poly_deg};
use super::super::{Form, Meter, Op, Q, Result, SignDomain, Value};
use super::poly::{MAX_LOG_ALIGN_EXP, MAX_LOG_MERGE_EXP, push_guard, reduced_rat};
use super::rat::{LogBase, LogRat, alg_int_pow};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

fn plain_deg_diff(n: &Value, d: &Value) -> Option<i64> {
    let (Value::Scalar(sn), Value::Scalar(sd)) = (n, d) else {
        return None;
    };
    if sn.form != Form::PLAIN
        || sd.form != Form::PLAIN
        || sn.p.is_empty()
        || sn.q.is_empty()
        || sd.p.is_empty()
        || sd.q.is_empty()
    {
        return None;
    }
    let dn = poly_deg(&sn.p) as i64 - poly_deg(&sn.q) as i64;
    let dd = poly_deg(&sd.p) as i64 - poly_deg(&sd.q) as i64;
    Some(dn - dd)
}

fn check_align_ratio(
    lhs: &LogRat,
    rhs: &LogRat,
    p: i64,
    q: u32,
    prim: Option<&Q>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(i64, i64, u32)>> {
    let p_abs = p.unsigned_abs() as u32;
    let (Ok(n1q), Ok(d1q), Ok(n2p), Ok(d2p)) = (
        alg_int_pow(&lhs.arg_num, q, line, m),
        alg_int_pow(&lhs.arg_den, q, line, m),
        alg_int_pow(&rhs.arg_num, p_abs, line, m),
        alg_int_pow(&rhs.arg_den, p_abs, line, m),
    ) else {
        return Ok(None);
    };
    let (Ok(num_side), Ok(den_side)) = (
        alg_binary(Op::Multiply, &n1q, if p > 0 { &d2p } else { &n2p }, line, m),
        alg_binary(Op::Multiply, &d1q, if p > 0 { &n2p } else { &d2p }, line, m),
    ) else {
        return Ok(None);
    };
    let Ok(ratio) = alg_binary(Op::Divide, &num_side, &den_side, line, m) else {
        return Ok(None);
    };
    let Some(gamma) = alg_constant_value(&ratio, line, m)? else {
        return Ok(None);
    };
    if gamma.sign_i8() <= 0 {
        return Ok(None);
    }
    if gamma == Q::one() {
        return Ok(Some((p, 0, q)));
    }
    if let Some(r) = prim
        && let Some(k) = exact_log_int(&gamma, r, m)?
        && k.unsigned_abs() <= MAX_LOG_MERGE_EXP as u64
    {
        return Ok(Some((p, k, q)));
    }
    Ok(None)
}

fn linear_merge_exponents(a1: &Q, a2: &Q) -> Option<(i64, i64, i64, u64)> {
    let (Ok((n1, d1)), Ok((n2, d2))) = (a1.exponent(), a2.exponent()) else {
        return None;
    };
    let lcm_d = (u64::from(d1) / u64::from(d1.gcd(d2))).checked_mul(u64::from(d2))?;
    if lcm_d > MAX_LOG_MERGE_EXP as u64 {
        return None;
    }
    let m1 = n1.checked_mul((lcm_d / u64::from(d1)) as i64)?;
    let m2 = n2.checked_mul((lcm_d / u64::from(d2)) as i64)?;
    let g_i64 = i64::try_from(m1.unsigned_abs().gcd(m2.unsigned_abs())).unwrap_or(1);
    let (e1, e2) = (m1 / g_i64, m2 / g_i64);
    (e1.unsigned_abs() <= MAX_LOG_MERGE_EXP as u64 && e2.unsigned_abs() <= MAX_LOG_MERGE_EXP as u64)
        .then_some((e1, e2, g_i64, lcm_d))
}

impl LogRat {
    fn align_args(
        lhs: &Self,
        rhs: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(i64, i64, u32)>> {
        let deg1 = plain_deg_diff(&lhs.arg_num, &lhs.arg_den);
        let deg2 = plain_deg_diff(&rhs.arg_num, &rhs.arg_den);
        let has_rad = [&lhs.arg_num, &lhs.arg_den, &rhs.arg_num, &rhs.arg_den]
            .into_iter()
            .any(|x| matches!(x.as_ref(), Value::Radical(_)));
        let max_exp = if deg1.is_some() && deg2.is_some() {
            MAX_LOG_ALIGN_EXP
        } else if has_rad {
            1
        } else {
            2
        };
        let prim = match &lhs.base {
            LogBase::Prim(r) => Some(r),
            _ => None,
        };
        for q in 1..=max_exp {
            for p_abs in 1..=max_exp {
                if p_abs.gcd(q) != 1 {
                    continue;
                }
                for sign in [1i64, -1i64] {
                    let p = sign * i64::from(p_abs);
                    if let (Some(d1), Some(d2)) = (deg1, deg2)
                        && i64::from(q) * d1 != p * d2
                    {
                        continue;
                    }
                    m.pay(1, 0)?;
                    if let Some(hit) = check_align_ratio(lhs, rhs, p, q, prim, line, m)? {
                        return Ok(Some(hit));
                    }
                }
            }
        }
        Ok(None)
    }

    fn merge_linear(
        op: Op,
        lhs: &Self,
        rhs: &Self,
        valid: Vec<bool>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let (Some((a1, c1)), Some((mut a2, mut c2))) = (lhs.linear_parts(), rhs.linear_parts())
        else {
            return Ok(None);
        };
        if op == Op::Subtract {
            a2 = a2.neg();
            c2 = c2.neg();
        }
        let c_sum = c1.checked_add(&c2, m.bits())?;
        if a1.is_zero() {
            let mut out = rhs.duplicate(m)?;
            out.num = poly_q::trim_zeros(vec![c_sum, a2]);
            out.valid = valid;
            return Ok(Some(out.normalize(m)?));
        }
        if a2.is_zero() {
            let mut out = lhs.duplicate(m)?;
            out.num = poly_q::trim_zeros(vec![c_sum, a1]);
            out.valid = valid;
            return Ok(Some(out.normalize(m)?));
        }
        let Some((e1, e2, g_i64, lcm_d)) = linear_merge_exponents(&a1, &a2) else {
            return Ok(None);
        };
        let raise_pair = |r: &Self, e: i64, m: &mut Meter<'_>| -> Result<(Value, Value)> {
            let eu = e.unsigned_abs() as u32;
            let n = alg_int_pow(&r.arg_num, eu, line, m)?;
            let d = alg_int_pow(&r.arg_den, eu, line, m)?;
            Ok(if e > 0 { (n, d) } else { (d, n) })
        };
        let (l_num, l_den) = raise_pair(lhs, e1, m)?;
        let (r_num, r_den) = raise_pair(rhs, e2, m)?;
        let arg_num = alg_binary(Op::Multiply, &l_num, &r_num, line, m)?;
        let arg_den = alg_binary(Op::Multiply, &l_den, &r_den, line, m)?;
        let scale = reduced_rat(g_i64, lcm_d as i64, m.bits())?;
        Ok(Some(
            Self {
                base: lhs.base.duplicate(m)?,
                arg_num: Box::new(arg_num),
                arg_den: Box::new(arg_den),
                num: poly_q::trim_zeros(vec![c_sum, scale]),
                den: vec![Q::one()],
                guards: Vec::new(),
                valid,
            }
            .normalize(m)?,
        ))
    }

    fn combine_aligned_polys(
        op: Op,
        lhs: (&[Q], &[Q]),
        rhs: (&[Q], &[Q]),
        guards: &mut Vec<super::super::super::arithmetic::P>,
        valid: &mut [bool],
        m: &mut Meter<'_>,
    ) -> Result<
        Option<(
            super::super::super::arithmetic::P,
            super::super::super::arithmetic::P,
        )>,
    > {
        let ((ln, ld), (rn, rd)) = (lhs, rhs);
        Ok(Some(match op {
            Op::Add | Op::Subtract => {
                let left = m.product(ln, rd)?;
                let right = m.product(rn, ld)?;
                (
                    m.combine(&left, &right, op == Op::Subtract)?,
                    m.product(ld, rd)?,
                )
            }
            Op::Multiply => (m.product(ln, rn)?, m.product(ld, rd)?),
            Op::Divide => {
                if rn.is_empty() {
                    valid.fill(false);
                    (vec![], vec![Q::one()])
                } else {
                    if !push_guard(guards, rn, m)? || !push_guard(guards, rd, m)? {
                        return Ok(None);
                    }
                    (m.product(ln, rd)?, m.product(ld, rn)?)
                }
            }
            _ => return Ok(None),
        }))
    }

    pub(super) fn combine_two(
        op: Op,
        a: &Self,
        d: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let mut valid = intersect_valid(&a.valid, &d.valid, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok(Some(Self::invalid_atom(line)));
        }
        if !a.base.same(&d.base, line, m)? {
            return Ok(None);
        }
        let mut lhs = a.duplicate(m)?;
        let mut rhs = d.duplicate(m)?;
        let (base_out, arg_num_out, arg_den_out) =
            if let Some((p, k, q)) = Self::align_args(&lhs, &rhs, line, m)? {
                if p.unsigned_abs() == 1 && q > 1 {
                    if !rhs.apply_affine_subst(p * i64::from(q), -p * k, 1, m)? {
                        return Ok(None);
                    }
                    (lhs.base, lhs.arg_num, lhs.arg_den)
                } else {
                    if !lhs.apply_affine_subst(p, k, q, m)? {
                        return Ok(None);
                    }
                    (rhs.base, rhs.arg_num, rhs.arg_den)
                }
            } else if matches!(op, Op::Add | Op::Subtract) {
                return Self::merge_linear(op, &lhs, &rhs, valid, line, m);
            } else {
                return Ok(None);
            };
        let mut guards = std::mem::take(&mut lhs.guards);
        for g in std::mem::take(&mut rhs.guards) {
            if !push_guard(&mut guards, &g, m)? {
                return Ok(None);
            }
        }
        let Some((num, den)) = Self::combine_aligned_polys(
            op,
            (&lhs.num, &lhs.den),
            (&rhs.num, &rhs.den),
            &mut guards,
            &mut valid,
            m,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(
            Self {
                base: base_out,
                arg_num: arg_num_out,
                arg_den: arg_den_out,
                num,
                den,
                guards,
                valid,
            }
            .normalize(m)?,
        ))
    }

    pub(super) fn combine_value(
        op: Op,
        a: &Value,
        d: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        match (a, d) {
            (Value::Log(la), Value::Log(ld)) => match (la.as_ref(), ld.as_ref()) {
                (super::Log::Rat(ra), super::Log::Rat(rd)) => {
                    Self::combine_two(op, ra, rd, line, m)
                }
                _ => Ok(None),
            },
            (Value::Log(la), other) | (other, Value::Log(la)) => {
                let super::Log::Rat(ra) = la.as_ref() else {
                    return Ok(None);
                };
                let Some((c, mask)) = plain_const_with_mask(other, line, m)? else {
                    return Ok(None);
                };
                let rc = ra.constant_like(c, mask, m)?;
                if matches!(a, Value::Log(_)) {
                    Self::combine_two(op, ra, &rc, line, m)
                } else {
                    Self::combine_two(op, &rc, ra, line, m)
                }
            }
            _ => Ok(None),
        }
    }
}
