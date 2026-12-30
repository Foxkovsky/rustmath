//! Independent affine argument alignment, linear sum merging, and rational
//! binary combination for `LogRat` in `math-cert`.
use super::super::exp::alg::{
    MAX_NEST_DEPTH, alg_binary, alg_constant_value, alg_defined_mask, alg_scale, copy_alg,
    intersect_valid, is_algebraic, is_log_operand, nest_depth, plain_const_with_mask,
};
use super::super::{CertError, Meter, Op, Q, Result, SignDomain, Value};
use super::poly::{MAX_LOG_MERGE_EXP, base_pow_checked, push_guard, reduced_rat};
use super::rat::{LogBase, LogRat, alg_int_pow};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Gcd;

// Replay never infers an exponent from polynomial degrees or samples.
// Signs and domains are checked separately, before the substitution.
pub(super) fn proposals(line: &dyn SignDomain) -> impl Iterator<Item = (i64, i64, u32)> {
    std::iter::once((1, 0, 1)).chain(line.power_relations().iter().copied())
}

fn check_relation(
    (a, b): (&Value, &Value),
    (c, d): (&Value, &Value),
    (p, k, q): (i64, i64, u32),
    base: Option<&LogBase>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if k != 0 && !matches!(base, Some(LogBase::Prim(_) | LogBase::Alg(_))) {
        return Ok(false);
    }
    let (c, d) = if p > 0 { (c, d) } else { (d, c) };
    let power = p.unsigned_abs() as u32;
    let mut cross = |num: &Value, den: &Value| {
        let n = alg_int_pow(num, q, line, m)?;
        let d = alg_int_pow(den, power, line, m)?;
        alg_binary(Op::Multiply, &n, &d, line, m)
    };
    let mut lhs = cross(a, d)?;
    let mut rhs = cross(b, c)?;
    if k != 0 {
        match base {
            Some(LogBase::Prim(r)) => {
                let Some(gamma) = base_pow_checked(r, k, m)? else {
                    return Ok(false);
                };
                rhs = alg_scale(&rhs, &gamma, line, m)?;
            }
            Some(LogBase::Alg(r))
                if k.unsigned_abs() <= 16
                    && [a, b, c, d, r.as_ref()].iter().all(
                        |v| matches!(v,Value::Scalar(s) if s.form==super::super::Form::PLAIN),
                    ) =>
            {
                let factor = alg_int_pow(r, k.unsigned_abs() as u32, line, m)?;
                let side = if k > 0 { &mut rhs } else { &mut lhs };
                *side = alg_binary(Op::Multiply, side, &factor, line, m)?;
            }
            _ => return Ok(false),
        }
    }
    let difference = alg_binary(Op::Subtract, &lhs, &rhs, line, m)?;
    // A zero numerator proves the identity only when the operands are
    // jointly defined somewhere. `Scalar::checked` collapses an all-false
    // valid mask into an empty numerator, which is not proof of cancellation.
    // Avoid a polynomial GCD for each unrelated proposal.
    if let Value::Scalar(s) = &difference
        && s.form == super::super::Form::PLAIN
    {
        return Ok(s.valid.iter().any(|v| *v) && s.p.is_empty() && !s.q.is_empty());
    }
    Ok(alg_constant_value(&difference, line, m)?.is_some_and(|x| x.is_zero()))
}

pub(super) fn relation(
    a: (&Value, &Value),
    b: (&Value, &Value),
    base: Option<&LogBase>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(i64, i64, u32)>> {
    for triple in proposals(line) {
        m.pay(1, 0)?;
        match check_relation(a, b, triple, base, line, m) {
            Ok(true) => return Ok(Some(triple)),
            Err(e @ CertError::BudgetExceeded(_)) => return Err(e),
            _ => {}
        }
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
    pub(in crate::real::expression) fn align_raw_args(
        base: &LogBase,
        a1: (&Value, &Value),
        a2: (&Value, &Value),
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(i64, i64, u32)>> {
        relation(a1, a2, Some(base), line, m)
    }

    fn align_args(
        lhs: &Self,
        rhs: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<(i64, i64, u32)>> {
        Self::align_raw_args(
            &lhs.base,
            (&lhs.arg_num, &lhs.arg_den),
            (&rhs.arg_num, &rhs.arg_den),
            line,
            m,
        )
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
        if !is_log_operand(&arg_num) || !is_log_operand(&arg_den) {
            return Ok(None);
        }
        let scale = reduced_rat(g_i64, lcm_d as i64, m.bits())?;
        let merged = Self {
            base: lhs.base.duplicate(m)?,
            arg_num: Box::new(arg_num),
            arg_den: Box::new(arg_den),
            num: poly_q::trim_zeros(vec![c_sum, scale]),
            den: vec![Q::one()],
            guards: Vec::new(),
            valid,
        }
        .normalize(m)?;
        Ok(Some(super::laws::try_collapse_surd_merge(merged, line, m)?))
    }

    pub(super) fn combine_two(
        op: Op,
        a: &Self,
        d: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let valid = intersect_valid(&a.valid, &d.valid, m)?;
        if valid.iter().all(|v| !*v) {
            return Ok(Some(Self::invalid_atom(line)));
        }
        let (mut lhs, mut rhs) = (a.duplicate(m)?, d.duplicate(m)?);
        match super::align_base::align_or_chain(op, a, d, &mut lhs, &mut rhs, line, m)? {
            super::align_base::BaseAlign::Aligned => {}
            super::align_base::BaseAlign::Chained(res) => return Ok(Some(*res)),
            super::align_base::BaseAlign::Incompatible => return Ok(None),
        }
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
            } else if op == Op::Divide {
                return super::laws::try_change_of_base_div(&lhs, &rhs, valid, line, m);
            } else {
                return Ok(None);
            };
        let mut guards = lhs.guards;
        for g in rhs.guards {
            if !push_guard(&mut guards, &g, m)? {
                return Ok(None);
            }
        }
        let (l, r) = (
            (lhs.num.as_slice(), lhs.den.as_slice()),
            (rhs.num.as_slice(), rhs.den.as_slice()),
        );
        let (num, den) =
            super::super::fraction::Axis::Logarithm.combine(op, l, r, &mut guards, m)?;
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

    pub(in crate::real::expression) fn combine_value(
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
                let log_on_left = matches!(a, Value::Log(_));
                if let Some((c, mask)) = plain_const_with_mask(other, line, m)? {
                    let rc = ra.constant_like(c, mask, m)?;
                    return if log_on_left {
                        Self::combine_two(op, ra, &rc, line, m)
                    } else {
                        Self::combine_two(op, &rc, ra, line, m)
                    };
                }
                lift_alg_add(op, ra, other, log_on_left, line, m)
            }
            _ => Ok(None),
        }
    }
}

fn lift_alg_add(
    op: Op,
    ra: &LogRat,
    other: &Value,
    log_on_left: bool,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRat>> {
    if !matches!(op, Op::Add | Op::Subtract) || !is_algebraic(other) {
        return Ok(None);
    }
    let (LogBase::Prim(r), Some((mut a1, mut c1))) = (&ra.base, ra.linear_parts()) else {
        return Ok(None);
    };
    if a1.is_zero()
        || nest_depth(&ra.arg_num) >= MAX_NEST_DEPTH - 1
        || nest_depth(&ra.arg_den) >= MAX_NEST_DEPTH - 1
    {
        return Ok(None);
    }
    let valid = intersect_valid(&ra.valid, &alg_defined_mask(other, line, m)?, m)?;
    let sign = if log_on_left && op == Op::Subtract {
        -1i64
    } else {
        1i64
    };
    if !log_on_left && op == Op::Subtract {
        (a1, c1) = (a1.neg(), c1.neg());
    }
    let bits = m.bits();
    let eff = Q::from_pair(sign, 1, bits)?.checked_div(&a1, bits)?;
    let num_exp = alg_scale(other, &eff, line, m)?;
    let Ok(e_num) = super::super::exp::Exp::from_const_base(r, &num_exp, line, m) else {
        return Ok(None);
    };
    let (arg_num, arg_den) = if let Ok(p) = alg_binary(Op::Multiply, &ra.arg_num, &e_num, line, m)
        && is_log_operand(&p)
    {
        (p, copy_alg(&ra.arg_den, m)?)
    } else {
        let den_exp = alg_scale(other, &eff.neg(), line, m)?;
        let Ok(e_den) = super::super::exp::Exp::from_const_base(r, &den_exp, line, m) else {
            return Ok(None);
        };
        let Ok(p) = alg_binary(Op::Multiply, &ra.arg_den, &e_den, line, m) else {
            return Ok(None);
        };
        if !is_log_operand(&p) {
            return Ok(None);
        }
        (copy_alg(&ra.arg_num, m)?, p)
    };
    Ok(Some(
        LogRat {
            base: ra.base.duplicate(m)?,
            arg_num: Box::new(arg_num),
            arg_den: Box::new(arg_den),
            num: poly_q::trim_zeros(vec![c1, a1]),
            den: vec![Q::one()],
            guards: Vec::new(),
            valid,
        }
        .normalize(m)?,
    ))
}
