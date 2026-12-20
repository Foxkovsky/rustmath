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

fn mod_int(args: &[Expr], depth: usize) -> Option<Int> {
    let [dividend, divisor] = args else {
        return None;
    };
    let dividend = closed_int(dividend, depth)?;
    let divisor = closed_int(divisor, depth)?;
    if divisor.is_zero() {
        return None;
    }
    let magnitude = divisor.abs();
    let mut remainder = dividend.checked_rem_euclid(&magnitude).ok()?;
    if divisor.is_negative() && !remainder.is_zero() {
        remainder = remainder.checked_sub(&magnitude).ok()?;
    }
    Some(remainder)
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
