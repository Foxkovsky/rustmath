//! Exact integer evaluation for closed gcd, lcm and mod calls.
#![forbid(unsafe_code)]

use crate::ast::{Expr, Unsupported};
use crate::num::Int;

fn budget() -> Unsupported {
    Unsupported::OutOfScope("combinatorics_budget")
}

fn as_int(expr: &Expr) -> Result<Int, Unsupported> {
    match expr {
        Expr::Int(value) => Ok(value.clone()),
        Expr::Rat(value) if value.is_integer() => Ok(value.numer()),
        _ => Err(budget()),
    }
}

pub(crate) fn gcd_int(args: &[Expr]) -> Result<Int, Unsupported> {
    if args.is_empty() {
        return Err(budget());
    }
    let mut total = Int::zero();
    for arg in args {
        total = total.gcd(&as_int(arg)?);
    }
    Ok(total)
}

pub(crate) fn lcm_int(args: &[Expr]) -> Result<Int, Unsupported> {
    if args.is_empty() {
        return Err(budget());
    }
    let mut total = Int::one();
    for arg in args {
        let value = as_int(arg)?;
        if value.is_zero() {
            return Ok(Int::zero());
        }
        let shared = total.gcd(&value);
        total = total
            .checked_div_exact(&shared)
            .map_err(|_| budget())?
            .ok_or_else(budget)?
            .checked_mul(&value.abs())
            .map_err(|_| budget())?;
    }
    Ok(total)
}

pub(crate) fn mod_int(dividend: &Expr, divisor: &Expr) -> Result<Int, Unsupported> {
    let dividend = as_int(dividend)?;
    let divisor = as_int(divisor)?;
    if divisor.is_zero() {
        return Err(budget());
    }
    let magnitude = divisor.abs();
    let mut remainder = dividend
        .checked_rem_euclid(&magnitude)
        .map_err(|_| budget())?;
    if divisor.is_negative() && !remainder.is_zero() {
        remainder = remainder.checked_sub(&magnitude).map_err(|_| budget())?;
    }
    Ok(remainder)
}
