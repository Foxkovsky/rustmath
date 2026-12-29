//! Variable-base logarithm reduction (`arg^q / base^p == 1` or `r^{pg/qg}`,
//! `log_b(b^k * rem) = k + log_b(rem)`) and `VarExp` power-aligned RHS /
//! power-log collapse in `math-algebra`.
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_algebraic,
    is_exp_operand,
};
use super::super::exp::factored::Factored;
use super::super::{Budget, Cover, Form, Item, Poly, Q, Result};
use super::align_base::{POWER_PAIRS, alg_quotient, check_power_pair, match_power_pair};
use super::rat::{ConstBaseKind, LogBase, LogRat, alg_int_pow, classify_const_base};
use math_kernel::op;

/// Extended power-pair matcher for `VarExp` algebraic RHS comparisons (`rhs^q == base^p`).
pub(in crate::lower) fn match_varexp_power_pair(
    cover: &mut Cover,
    base: &Item,
    rhs: &Item,
    b: &mut Budget,
) -> Result<Option<(i64, u32)>> {
    if let Some(hit) = match_power_pair(cover, base, rhs, b)? {
        return Ok(Some(hit));
    }
    let small_plain = matches!(
        base,
        Item::Value(Form::PLAIN, f)
            if f.numerator().degree().unwrap_or(0) <= 2
                && f.denominator().degree().unwrap_or(0) <= 2
    );
    if !small_plain {
        return Ok(None);
    }
    for p_abs in 5..=16i64 {
        for p in [p_abs, -p_abs] {
            if check_power_pair(cover, base, rhs, p, 1, b)? {
                return Ok(Some((p, 1)));
            }
        }
    }
    Ok(None)
}

/// Reduces `log_{base}(arg)` when `arg^q / base^p` is `1`, a primitive power `r^{pg/qg}`,
/// or when `base` cleanly divides polynomial `arg`.
pub(super) fn try_reduce_var_base_log(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    for (p, q) in POWER_PAIRS {
        let p_abs = p.unsigned_abs() as u32;
        let (Ok(aq), Ok(bp)) = (
            alg_int_pow(cover, arg, q, b),
            alg_int_pow(cover, base_item, p_abs, b),
        ) else {
            continue;
        };
        let Ok(ratio) = (if p > 0 {
            alg_binary(cover, op::DIV, &aq, &bp, b)
        } else {
            alg_binary(cover, op::MUL, &aq, &bp, b)
        }) else {
            continue;
        };
        if alg_constant_value(&ratio, b)?.is_some_and(|c| c.is_one()) {
            let val = const_alg(Q::ratio(p, i64::from(q))?);
            return Ok(Some(cover.require(&val, &[arg, base_item], b)?));
        }
        if let ConstBaseKind::PrimPower(r, pg, qg) = classify_const_base(&ratio, b)?
            && pg != 0
            && pg.unsigned_abs() <= 32
            && qg <= 8
            && let Some(slope_n) = p.checked_mul(i64::from(qg))
            && let Some(den_n) = i64::from(q).checked_mul(i64::from(qg))
        {
            return Ok(Some(Item::Log(Box::new(super::Log::Rat(
                LogRat {
                    base: LogBase::Prim(r),
                    arg_num: Box::new(copy_alg(base_item, b)?),
                    arg_den: Box::new(const_alg(Q::one())),
                    num: Poly::from_coefficients(vec![Q::from(pg), Q::from(slope_n)]),
                    den: Poly::from_coefficients(vec![Q::zero(), Q::from(den_n)]),
                    guards: vec![Poly::variable()],
                    invalid: false,
                }
                .normalize(b)?,
            )))));
        }
    }
    try_factor_base_from_arg(cover, arg, base_item, b)
}

fn try_factor_base_from_arg(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let (Item::Value(Form::PLAIN, fa), Item::Value(Form::PLAIN, fb)) = (arg, base_item) else {
        return Ok(None);
    };
    if !fa.denominator().is_constant() || !fb.denominator().is_constant() {
        return Ok(None);
    }
    let deg_a = fa.numerator().degree().unwrap_or(0);
    let deg_b = fb.numerator().degree().unwrap_or(0);
    if deg_b == 0 || deg_a <= deg_b {
        return Ok(None);
    }
    let mut rem = copy_alg(arg, b)?;
    let mut k = 0i64;
    for _ in 0..3 {
        let Ok(next) = alg_binary(cover, op::DIV, &rem, base_item, b) else {
            break;
        };
        let Item::Value(Form::PLAIN, fn_) = &next else {
            break;
        };
        if !fn_.denominator().is_constant() {
            break;
        }
        let next_deg = fn_.numerator().degree().unwrap_or(0);
        if next_deg == 0 || next_deg >= deg_a {
            break;
        }
        rem = next;
        k += 1;
    }
    if k == 0 {
        return Ok(None);
    }
    Ok(Some(Item::Log(Box::new(super::Log::Rat(
        LogRat {
            base: LogBase::Alg(Box::new(copy_alg(base_item, b)?)),
            arg_num: Box::new(rem),
            arg_den: Box::new(const_alg(Q::one())),
            num: Poly::from_coefficients(vec![Q::from(k), Q::one()]),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: false,
        }
        .normalize(b)?,
    )))))
}

/// Variable-base power-log collapse: `base^{c0 + k * log_{b_log}(N/D)} = base^{c0} * (N/D)^{k*p/q}`
/// when `base^q == b_log^p`, preserving `base > 0`, `base` domain, and `exponent` domain.
pub(in crate::lower) fn try_var_log_collapse(
    cover: &mut Cover,
    base: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Item::Log(lg) = exponent else {
        return Ok(None);
    };
    let super::Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    let (LogBase::Alg(b_log), Some((k, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if lr.invalid || !lr.guards.is_empty() || k.is_zero() {
        return Ok(None);
    }
    let Some((p, q)) = match_power_pair(cover, b_log, base, b)? else {
        return Ok(None);
    };
    let eff_k = k.mul(&Q::ratio(p, i64::from(q))?, b)?;
    let (Some((en, ed)), Some((cn, cd))) = (eff_k.exponent(), c0.exponent()) else {
        return Ok(None);
    };
    if en.unsigned_abs() > 8 || ed > 4 || cn.unsigned_abs() > 8 || cd > 4 {
        return Ok(None);
    }
    let Some(u) = alg_quotient(cover, &lr.arg_num, &lr.arg_den, b)? else {
        return Ok(None);
    };
    let Ok(u_pow) = cover.power(&u, &const_alg(eff_k), b) else {
        return Ok(None);
    };
    let raw = if c0.is_zero() {
        u_pow
    } else {
        let Ok(b_pow) = cover.power(base, &const_alg(c0), b) else {
            return Ok(None);
        };
        let Ok(prod) = alg_binary(cover, op::MUL, &b_pow, &u_pow, b) else {
            return Ok(None);
        };
        prod
    };
    if !is_algebraic(&raw) && !is_exp_operand(&raw) {
        return Ok(None);
    }
    cover.needs_sign_domain = true;
    cover.compare(base, &const_alg(Q::zero()), b)?;
    alg_domain_cuts(cover, base, b)?;
    lr.domain_cuts(cover, b)?;
    Ok(Some(cover.require(&raw, &[base, exponent], b)?))
}

/// Base-swap power-log reduction: `B^{c0 + k * log_r(r2^{p2/q2})} = B^{c0} * r2^{(k*p2/q2)*log_r(B)}`,
/// preserving `B > 0`, `B` domain, and `exponent` domain.
pub(in crate::lower) fn try_var_log_base_swap(
    cover: &mut Cover,
    base: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Item::Log(lg) = exponent else {
        return Ok(None);
    };
    let super::Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    let (LogBase::Prim(r), Some((k, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if lr.invalid || !lr.guards.is_empty() || k.is_zero() {
        return Ok(None);
    }
    let Some(arg) = alg_quotient(cover, &lr.arg_num, &lr.arg_den, b)? else {
        return Ok(None);
    };
    let ConstBaseKind::PrimPower(r2, p2, q2) = classify_const_base(&arg, b)? else {
        return Ok(None);
    };
    if p2 == 0 {
        return Ok(None);
    }
    let eff_k = k.mul(&Q::ratio(p2, i64::from(q2))?, b)?;
    let Ok(log_b) = cover.logarithm(base, Some(&const_alg(r.clone())), b) else {
        return Ok(None);
    };
    let scaled_log = if is_algebraic(&log_b) {
        alg_scale(cover, &log_b, &eff_k, b)?
    } else {
        cover.log_binary(op::MUL, &const_alg(eff_k), &log_b, b)?
    };
    let Ok(exp_val) = cover.power(&const_alg(r2), &scaled_log, b) else {
        return Ok(None);
    };
    let raw = if c0.is_zero() {
        exp_val
    } else {
        let Some((cn, cd)) = c0.exponent() else {
            return Ok(None);
        };
        if cn.unsigned_abs() > 8 || cd > 4 {
            return Ok(None);
        }
        let Ok(b_pow) = cover.power(base, &const_alg(c0), b) else {
            return Ok(None);
        };
        if !is_algebraic(&b_pow) {
            return Ok(None);
        }
        Item::Factored(Box::new(Factored::combine(op::MUL, &b_pow, &exp_val, b)?))
    };
    cover.needs_sign_domain = true;
    cover.compare(base, &const_alg(Q::zero()), b)?;
    alg_domain_cuts(cover, base, b)?;
    lr.domain_cuts(cover, b)?;
    Ok(Some(raw))
}

pub(super) fn read_var_base_log(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    b: &mut Budget,
) -> Result<Item> {
    if let Some(res) = try_reduce_var_base_log(cover, arg, base_item, b)? {
        return Ok(res);
    }
    let base = LogBase::Alg(Box::new(copy_alg(base_item, b)?));
    Ok(LogRat::atom(
        base,
        copy_alg(arg, b)?,
        Poly::variable(),
        Poly::one(),
        Vec::new(),
    ))
}
