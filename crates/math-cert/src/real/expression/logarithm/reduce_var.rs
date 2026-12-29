//! Independent checked variable-base logarithm reduction (`arg^q / base^p == 1`
//! or `r^{pg/qg}`, `log_b(b^k * rem) = k + log_b(rem)`) and `VarExp` power-aligned
//! RHS / power-log collapse in `math-cert`.
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg, is_algebraic, is_exp_operand,
};
use super::super::exp::factored::Factored;
use super::super::exp::poly::poly_deg;
use super::super::{Form, Meter, Op, Q, Result, Scalar, SignDomain, Value};
use super::align_base::{POWER_PAIRS, alg_quotient, check_power_pair, match_power_pair};
use super::poly::reduced_rat;
use super::rat::{ConstBaseKind, LogBase, LogRat, alg_int_pow, classify_const_base};

/// Extended power-pair matcher for `VarExp` algebraic RHS comparisons (`rhs^q == base^p`).
pub(in crate::real::expression) fn match_varexp_power_pair(
    base: &Value,
    rhs: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(i64, u32)>> {
    if let Some(hit) = match_power_pair(base, rhs, line, m)? {
        return Ok(Some(hit));
    }
    let small_plain = matches!(
        base,
        Value::Scalar(s)
            if s.form == Form::PLAIN && poly_deg(&s.p) <= 2 && poly_deg(&s.q) <= 2
    );
    if !small_plain {
        return Ok(None);
    }
    for p_abs in 5..=16i64 {
        for p in [p_abs, -p_abs] {
            if check_power_pair(base, rhs, p, 1, line, m)? {
                return Ok(Some((p, 1)));
            }
        }
    }
    Ok(None)
}

fn reduce_var_log_ratio(
    ratio: &Value,
    base_val: &Value,
    p: i64,
    q: u32,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if alg_constant_value(ratio, line, m)?.is_some_and(|c| c == Q::one()) {
        let c = reduced_rat(p, i64::from(q), m.bits())?;
        return Ok(Some(Value::Scalar(Scalar::checked(
            vec![c],
            vec![Q::one()],
            valid.to_vec(),
        ))));
    }
    if let ConstBaseKind::PrimPower(r, pg, qg) = classify_const_base(ratio, m)?
        && pg != 0
        && pg.unsigned_abs() <= 32
        && qg <= 8
        && let Some(slope_n) = p.checked_mul(i64::from(qg))
        && let Some(den_n) = i64::from(q).checked_mul(i64::from(qg))
    {
        let bits = m.bits();
        return Ok(Some(Value::Log(Box::new(super::Log::Rat(
            LogRat {
                base: LogBase::Prim(r),
                arg_num: Box::new(copy_alg(base_val, m)?),
                arg_den: Box::new(const_alg(Q::one(), line)),
                num: vec![Q::from_pair(pg, 1, bits)?, Q::from_pair(slope_n, 1, bits)?],
                den: vec![Q::zero(), Q::from_pair(den_n, 1, bits)?],
                guards: vec![vec![Q::zero(), Q::one()]],
                valid: valid.to_vec(),
            }
            .normalize(m)?,
        )))));
    }
    Ok(None)
}

/// Reduces `log_{base}(arg)` when `arg^q / base^p` is `1`, a primitive power `r^{pg/qg}`,
/// or when `base` cleanly divides polynomial `arg`.
pub(super) fn try_reduce_var_base_log(
    arg: &Value,
    base_val: &Value,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    for (p, q) in POWER_PAIRS {
        let p_abs = p.unsigned_abs() as u32;
        let (Ok(aq), Ok(bp)) = (
            alg_int_pow(arg, q, line, m),
            alg_int_pow(base_val, p_abs, line, m),
        ) else {
            continue;
        };
        let Ok(ratio) = (if p > 0 {
            alg_binary(Op::Divide, &aq, &bp, line, m)
        } else {
            alg_binary(Op::Multiply, &aq, &bp, line, m)
        }) else {
            continue;
        };
        if let Some(res) = reduce_var_log_ratio(&ratio, base_val, p, q, valid, line, m)? {
            return Ok(Some(res));
        }
    }
    try_factor_base_from_arg(arg, base_val, valid, line, m)
}

fn try_factor_base_from_arg(
    arg: &Value,
    base_val: &Value,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let (Value::Scalar(sa), Value::Scalar(sb)) = (arg, base_val) else {
        return Ok(None);
    };
    if sa.form != Form::PLAIN || sb.form != Form::PLAIN || sa.q.len() != 1 || sb.q.len() != 1 {
        return Ok(None);
    }
    let (deg_a, deg_b) = (poly_deg(&sa.p), poly_deg(&sb.p));
    if deg_b == 0 || deg_a <= deg_b {
        return Ok(None);
    }
    let mut rem = copy_alg(arg, m)?;
    let mut k = 0i64;
    for _ in 0..3 {
        let Ok(next) = alg_binary(Op::Divide, &rem, base_val, line, m) else {
            break;
        };
        let Value::Scalar(sn) = &next else {
            break;
        };
        if sn.form != Form::PLAIN {
            break;
        }
        let Ok((rp, rq)) = super::super::super::arithmetic::reduce(&sn.p, &sn.q, m) else {
            break;
        };
        let next_deg = poly_deg(&rp);
        if rq.len() != 1 || next_deg == 0 || next_deg >= deg_a {
            break;
        }
        rem = Value::Scalar(Scalar::checked(rp, rq, valid.to_vec()));
        k += 1;
    }
    if k == 0 {
        return Ok(None);
    }
    Ok(Some(Value::Log(Box::new(super::Log::Rat(
        LogRat {
            base: LogBase::Alg(Box::new(copy_alg(base_val, m)?)),
            arg_num: Box::new(rem),
            arg_den: Box::new(const_alg(Q::one(), line)),
            num: vec![Q::from_pair(k, 1, m.bits())?, Q::one()],
            den: vec![Q::one()],
            guards: Vec::new(),
            valid: valid.to_vec(),
        }
        .normalize(m)?,
    )))))
}

/// Variable-base power-log collapse: `base^{c0 + k * log_{b_log}(N/D)} = base^{c0} * (N/D)^{k*p/q}`
/// when `base^q == b_log^p`, masking to `valid` (`base > 0`, `base` defined, `lr.defined_mask`).
pub(in crate::real::expression) fn try_var_log_collapse(
    base: &Value,
    exponent: &Value,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Value::Log(lg) = exponent else {
        return Ok(None);
    };
    let super::Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    let (LogBase::Alg(b_log), Some((k, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if !lr.guards.is_empty() || k.is_zero() {
        return Ok(None);
    }
    let Some((p, q)) = match_power_pair(b_log, base, line, m)? else {
        return Ok(None);
    };
    let bits = m.bits();
    let eff_k = k.checked_mul(&reduced_rat(p, i64::from(q), bits)?, bits)?;
    let (Ok((en, ed)), Ok((cn, cd))) = (eff_k.exponent(), c0.exponent()) else {
        return Ok(None);
    };
    if en.unsigned_abs() > 8 || ed > 4 || cn.unsigned_abs() > 8 || cd > 4 {
        return Ok(None);
    }
    let Some(u) = alg_quotient(&lr.arg_num, &lr.arg_den, line, m)? else {
        return Ok(None);
    };
    let ek_val = const_alg(eff_k, line);
    let Ok(u_pow) = Value::arithmetic(Op::Power, &[&u, &ek_val], line, m) else {
        return Ok(None);
    };
    let raw = if c0.is_zero() {
        u_pow
    } else {
        let c0_val = const_alg(c0, line);
        let Ok(b_pow) = Value::arithmetic(Op::Power, &[base, &c0_val], line, m) else {
            return Ok(None);
        };
        let Ok(prod) = alg_binary(Op::Multiply, &b_pow, &u_pow, line, m) else {
            return Ok(None);
        };
        prod
    };
    if !is_algebraic(&raw) && !is_exp_operand(&raw) {
        return Ok(None);
    }
    Ok(Some(super::eval::apply_valid_mask_alg(raw, valid, m)?))
}

/// Base-swap power-log reduction: `B^{c0 + k * log_r(r2^{p2/q2})} = B^{c0} * r2^{(k*p2/q2)*log_r(B)}`,
/// preserving `valid` (`B > 0`, `B` defined, `exponent` defined).
pub(in crate::real::expression) fn try_var_log_base_swap(
    base: &Value,
    exponent: &Value,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Value::Log(lg) = exponent else {
        return Ok(None);
    };
    let super::Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    let (LogBase::Prim(r), Some((k, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if !lr.guards.is_empty() || k.is_zero() {
        return Ok(None);
    }
    let Some(arg) = alg_quotient(&lr.arg_num, &lr.arg_den, line, m)? else {
        return Ok(None);
    };
    let ConstBaseKind::PrimPower(r2, p2, q2) = classify_const_base(&arg, m)? else {
        return Ok(None);
    };
    if p2 == 0 {
        return Ok(None);
    }
    let bits = m.bits();
    let eff_k = k.checked_mul(&reduced_rat(p2, i64::from(q2), bits)?, bits)?;
    let Ok(log_b) = LogRat::read_value(base, Some(&const_alg(r.clone(), line)), line, m) else {
        return Ok(None);
    };
    let scaled_log = if is_algebraic(&log_b) {
        alg_scale(&log_b, &eff_k, line, m)?
    } else {
        super::Log::binary(Op::Multiply, &const_alg(eff_k, line), Some(&log_b), line, m)?
    };
    let Ok(exp_val) = Value::arithmetic(Op::Power, &[&const_alg(r2, line), &scaled_log], line, m)
    else {
        return Ok(None);
    };
    let raw = if c0.is_zero() {
        exp_val
    } else {
        let Ok((cn, cd)) = c0.exponent() else {
            return Ok(None);
        };
        if cn.unsigned_abs() > 8 || cd > 4 {
            return Ok(None);
        }
        let Ok(b_pow) = Value::arithmetic(Op::Power, &[base, &const_alg(c0, line)], line, m) else {
            return Ok(None);
        };
        if !is_algebraic(&b_pow) {
            return Ok(None);
        }
        Value::Factored(Box::new(Factored::combine(
            Op::Multiply,
            &b_pow,
            &exp_val,
            line,
            m,
        )?))
    };
    Ok(Some(super::super::domain::mask_value(&raw, valid, m)?))
}
