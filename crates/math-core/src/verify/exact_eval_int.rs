//! Exact GCD, LCM and modular reductions for the independent verifier.

use crate::ast::Expr;
use crate::num::Int;

/// Reads a signed integer literal, sum, product, power, or nested number-theory call.
pub(super) fn closed_int(expr: &Expr, depth: usize) -> Option<Int> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Some(value.clone()),
        Expr::Rat(value) if value.is_integer() => Some(value.numer()),
        Expr::Pow(base, exp) => {
            let base = closed_int(base, next)?;
            let power = u32::try_from(closed_int(exp, next)?.to_i64()?).ok()?;
            if power == 0 && base.is_zero() {
                return None;
            }
            base.checked_pow(power).ok()
        }
        Expr::Mul(items) => items.iter().try_fold(Int::one(), |total, item| {
            total.checked_mul(&closed_int(item, next)?).ok()
        }),
        Expr::Add(items) => items.iter().try_fold(Int::zero(), |total, item| {
            total.checked_add(&closed_int(item, next)?).ok()
        }),
        Expr::Func(crate::ast::FuncKind::Gcd, args) => gcd_int(args, next),
        Expr::Func(crate::ast::FuncKind::Lcm, args) => lcm_int(args, next),
        Expr::Func(crate::ast::FuncKind::Mod, args) => mod_int(args, next),
        _ => None,
    }
}

fn arguments(args: &[Expr], depth: usize) -> Option<Vec<Int>> {
    args.iter().map(|arg| closed_int(arg, depth)).collect()
}

fn gcd_int(args: &[Expr], depth: usize) -> Option<Int> {
    let values = arguments(args, depth)?;
    if values.is_empty() {
        return None;
    }
    Some(
        values
            .into_iter()
            .fold(Int::zero(), |total, value| total.gcd(&value)),
    )
}

fn lcm_int(args: &[Expr], depth: usize) -> Option<Int> {
    let values = arguments(args, depth)?;
    if values.is_empty() {
        return None;
    }
    let mut total = Int::one();
    for value in values {
        if value.is_zero() {
            return Some(Int::zero());
        }
        let divisor = total.gcd(&value);
        total = total
            .checked_div_exact(&divisor)
            .ok()
            .flatten()?
            .checked_mul(&value.abs())
            .ok()?;
    }
    Some(total)
}

const MAX_MOD_BOUND: i64 = 1_000_000_000_000;

fn mod_int(args: &[Expr], depth: usize) -> Option<Int> {
    let [dividend_expr, divisor_expr] = args else {
        return None;
    };
    let divisor = closed_int(divisor_expr, depth)?;
    if divisor.is_zero() {
        return None;
    }
    let Some(dividend) = closed_int(dividend_expr, depth) else {
        return mod_expr_fast(dividend_expr, &divisor, depth);
    };
    let magnitude = divisor.abs();
    let mut remainder = dividend.checked_rem_euclid(&magnitude).ok()?;
    if divisor.is_negative() && !remainder.is_zero() {
        remainder = remainder.checked_sub(&magnitude).ok()?;
    }
    Some(remainder)
}

fn mod_expr_fast(dividend: &Expr, divisor: &Int, depth: usize) -> Option<Int> {
    let mag_i64 = divisor.abs().to_i64()?;
    if !(1..=MAX_MOD_BOUND).contains(&mag_i64) {
        return None;
    }
    let m = u128::try_from(mag_i64).ok()?;
    let rem_u = eval_expr_mod(dividend, m, depth)?;
    let mut rem = Int::from_i64(i64::try_from(rem_u).ok()?);
    if divisor.is_negative() && !rem.is_zero() {
        rem = rem.checked_sub(&divisor.abs()).ok()?;
    }
    Some(rem)
}

fn eval_expr_mod(expr: &Expr, modulus: u128, depth: usize) -> Option<u128> {
    if depth > 64 {
        return None;
    }
    let m_int = Int::from_i64(i64::try_from(modulus).ok()?);
    if let Some(v) = closed_int(expr, depth) {
        let r = v.checked_rem_euclid(&m_int).ok()?.to_i64()?;
        return u128::try_from(r).ok();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(xs) => {
            let mut acc = 0u128;
            for x in xs {
                acc = (acc + eval_expr_mod(x, modulus, next)?) % modulus;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = 1u128 % modulus;
            for x in xs {
                acc = acc.checked_mul(eval_expr_mod(x, modulus, next)?)? % modulus;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let exp_val = closed_int(exp, next)?.to_i64()?;
            if !(0..=MAX_MOD_BOUND).contains(&exp_val) {
                return None;
            }
            if exp_val == 0 {
                let b = closed_int(base, next)?;
                return (!b.is_zero()).then_some(1u128 % modulus);
            }
            let b = eval_expr_mod(base, modulus, next)?;
            pow_mod(b, u64::try_from(exp_val).ok()?, modulus)
        }
        _ => None,
    }
}

fn pow_mod(mut base: u128, mut exp: u64, modulus: u128) -> Option<u128> {
    let mut acc = 1u128 % modulus;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.checked_mul(base)? % modulus;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.checked_mul(base)? % modulus;
        }
    }
    Some(acc)
}

pub(crate) fn gcd_reduction(args: &[Expr]) -> Option<Expr> {
    gcd_int(args, 0).map(Expr::Int)
}

pub(crate) fn lcm_reduction(args: &[Expr]) -> Option<Expr> {
    lcm_int(args, 0).map(Expr::Int)
}

pub(crate) fn mod_reduction(args: &[Expr]) -> Option<Expr> {
    mod_int(args, 0).map(Expr::Int)
}
