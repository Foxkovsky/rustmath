//! Independent integer number-theory verifier for `Obligation::NumberTheoryCheck`.
//!
//! Every value is recomputed from exact `Int` arithmetic here; no engine code is
//! called, so a printing bug in the solver cannot certify itself.

use crate::ast::{Confidence, Expr, FuncKind, Step, VerifyFailure};
use crate::num::Int;

const MAX_PRIME_FACTOR_VALUE: i128 = 1_000_000_000_000;

/// Verifies a GCD, LCM, mod or prime-factorization step.
pub(super) fn check(step: &Step) -> Result<Confidence, VerifyFailure> {
    if let Expr::Func(FuncKind::PrimeFactor, args) = &step.before {
        return prime_factor_result(args, &step.after);
    }
    let Some(expected) = nt_value(&step.before) else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let actual = integer_of(&step.after).or_else(|| nt_value(&step.after));
    if actual.as_ref() == Some(&expected) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NumberTheoryMismatch)
    }
}

fn nt_value(expr: &Expr) -> Option<Int> {
    match expr {
        Expr::Func(FuncKind::Gcd, args) => gcd_value(args, 0),
        Expr::Func(FuncKind::Lcm, args) => lcm_value(args, 0),
        Expr::Func(FuncKind::Mod, args) => mod_value(args, 0),
        _ => None,
    }
}

fn arguments(args: &[Expr], depth: usize) -> Option<Vec<Int>> {
    args.iter().map(|arg| signed_int(arg, depth)).collect()
}

fn gcd_value(args: &[Expr], depth: usize) -> Option<Int> {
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

fn lcm_value(args: &[Expr], depth: usize) -> Option<Int> {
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

fn mod_value(args: &[Expr], depth: usize) -> Option<Int> {
    let [dividend, divisor] = args else {
        return None;
    };
    let dividend = signed_int(dividend, depth)?;
    let divisor = signed_int(divisor, depth)?;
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

fn prime_factor_result(args: &[Expr], after: &Expr) -> Result<Confidence, VerifyFailure> {
    let [arg] = args else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    let value = signed_int(arg, 0)
        .filter(|number| !number.is_zero())
        .and_then(|number| number.to_i64())
        .filter(|number| i128::from(number.unsigned_abs()) <= MAX_PRIME_FACTOR_VALUE)
        .ok_or(VerifyFailure::NumberTheoryMismatch)?;
    let total = Int::from_i64(value);
    let expected_neg = usize::from(value < 0);
    match decomposition(after, 0) {
        Some((product, all_prime, neg_ones))
            if all_prime && neg_ones == expected_neg && product == total =>
        {
            Ok(Confidence::Proved)
        }
        _ => Err(VerifyFailure::NumberTheoryMismatch),
    }
}

/// Returns `(product, all_prime, neg_one_count)` for a prime-power expression.
fn decomposition(expr: &Expr, depth: usize) -> Option<(Int, bool, usize)> {
    if depth > 64 {
        return None;
    }
    match expr {
        Expr::Int(value) => {
            if value == &Int::from_i64(-1) {
                Some((value.clone(), true, 1))
            } else {
                Some((value.clone(), is_prime(value), 0))
            }
        }
        Expr::Mul(items) => {
            if items.is_empty() {
                return None;
            }
            let mut product = Int::one();
            let mut all_prime = true;
            let mut neg_ones = 0usize;
            for item in items {
                let (value, prime, neg) = decomposition(item, depth + 1)?;
                product = product.checked_mul(&value).ok()?;
                all_prime &= prime;
                neg_ones = neg_ones.saturating_add(neg);
            }
            Some((product, all_prime, neg_ones))
        }
        Expr::Pow(base, exponent) => {
            let base = integer_ref(base)?;
            let power = exp_u32(exponent)?;
            Some((base.checked_pow(power).ok()?, is_prime(base), 0))
        }
        _ => None,
    }
}

fn exp_u32(expr: &Expr) -> Option<u32> {
    let value = integer_ref(expr)?.to_i64()?;
    u32::try_from(value).ok().filter(|power| *power > 0)
}

fn integer_of(expr: &Expr) -> Option<Int> {
    signed_int(expr, 0)
}

/// Evaluates a small signed integer literal or product of literals.
fn signed_int(expr: &Expr, depth: usize) -> Option<Int> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Some(value.clone()),
        Expr::Rat(value) if value.is_integer() => Some(value.numer()),
        Expr::Mul(items) => items.iter().try_fold(Int::one(), |total, item| {
            total.checked_mul(&signed_int(item, next)?).ok()
        }),
        Expr::Add(items) => items.iter().try_fold(Int::zero(), |total, item| {
            total.checked_add(&signed_int(item, next)?).ok()
        }),
        Expr::Func(FuncKind::Gcd, args) => gcd_value(args, next),
        Expr::Func(FuncKind::Lcm, args) => lcm_value(args, next),
        Expr::Func(FuncKind::Mod, args) => mod_value(args, next),
        _ => None,
    }
}

fn integer_ref(expr: &Expr) -> Option<&Int> {
    match expr {
        Expr::Int(value) => Some(value),
        _ => None,
    }
}

/// Deterministic trial-division primality test for bounded integers.
fn is_prime(value: &Int) -> bool {
    let Some(number) = value.to_i64() else {
        return false;
    };
    if number < 2 || i128::from(number) > MAX_PRIME_FACTOR_VALUE {
        return false;
    }
    let mut divisor = 2i64;
    while divisor.saturating_mul(divisor) <= number {
        if number % divisor == 0 {
            return false;
        }
        divisor = if divisor == 2 { 3 } else { divisor + 2 };
    }
    true
}
