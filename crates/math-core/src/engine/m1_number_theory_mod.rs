//! Bounded fast modular exponentiation and integer expression reduction mod `m`.
#![forbid(unsafe_code)]

use crate::ast::Expr;
use crate::num::Int;

const MAX_MOD_BOUND: i64 = 1_000_000_000_000;

/// Evaluates `dividend mod divisor` via binary exponentiation when direct integer
/// evaluation overflows, preserving the signed-divisor remainder convention.
pub(super) fn mod_expr_fast(
    dividend: &Expr,
    divisor: &Int,
    depth: usize,
    eval_closed: fn(&Expr, usize) -> Option<Int>,
) -> Option<Int> {
    if depth > 64 {
        return None;
    }
    let mag_i64 = divisor.abs().to_i64()?;
    if !(1..=MAX_MOD_BOUND).contains(&mag_i64) {
        return None;
    }
    let m = u128::try_from(mag_i64).ok()?;
    let rem_u = eval_expr_mod(dividend, m, depth, eval_closed)?;
    let mut rem = Int::from_i64(i64::try_from(rem_u).ok()?);
    if divisor.is_negative() && !rem.is_zero() {
        rem = rem.checked_sub(&divisor.abs()).ok()?;
    }
    Some(rem)
}

fn eval_expr_mod(
    expr: &Expr,
    modulus: u128,
    depth: usize,
    eval_closed: fn(&Expr, usize) -> Option<Int>,
) -> Option<u128> {
    if depth > 64 {
        return None;
    }
    let m_int = Int::from_i64(i64::try_from(modulus).ok()?);
    if let Some(v) = eval_closed(expr, depth + 1) {
        let r = v.checked_rem_euclid(&m_int).ok()?.to_i64()?;
        return u128::try_from(r).ok();
    }
    match expr {
        Expr::Add(xs) => {
            let mut acc = 0u128;
            for x in xs {
                acc = (acc + eval_expr_mod(x, modulus, depth + 1, eval_closed)?) % modulus;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = 1u128 % modulus;
            for x in xs {
                let term = eval_expr_mod(x, modulus, depth + 1, eval_closed)?;
                acc = acc.checked_mul(term)? % modulus;
            }
            Some(acc)
        }
        Expr::Pow(base, exp) => {
            let exp_val = eval_closed(exp, depth + 1)?.to_i64()?;
            if !(0..=MAX_MOD_BOUND).contains(&exp_val) {
                return None;
            }
            if exp_val == 0 {
                let b = eval_closed(base, depth + 1)?;
                return (!b.is_zero()).then_some(1u128 % modulus);
            }
            let b = eval_expr_mod(base, modulus, depth + 1, eval_closed)?;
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
