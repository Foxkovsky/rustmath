//! Exact power-of-power and logarithm identity folds.
//!
//! These rewrites only hold on a positive (or, for even powers, nonzero)
//! argument; the engine records the matching guard before canonicalization.

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::Rat;

use super::eval::{as_int, as_rat, rat_to_expr, to_unsupported};
use super::powers_logs::is_combining_base;

/// `(u^m)^n -> u^(m*n)` for an integer `n`, exact where the inner power is real.
pub(crate) fn nested_power(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let Expr::Pow(inner, inner_exp) = base else {
        return None;
    };
    let outer = as_rat(exponent)?;
    if !outer.is_integer() || outer.is_zero() {
        return None;
    }
    if outer.is_negative()
        && (matches!(inner.as_ref(), Expr::Symbol(_))
            || (!inner.free_symbols().is_empty()
                && !as_rat(inner_exp).is_some_and(|v| v.is_integer() && v.is_positive())))
    {
        return None;
    }
    let combined = match as_rat(inner_exp) {
        Some(value) => {
            if is_even_int(&value.denom())
                && inner.free_symbols().is_empty()
                && !is_nonnegative_const(inner)
            {
                return None;
            }
            rat_to_expr(&value.checked_mul(&outer).ok()?)
        }
        None => {
            if !is_combining_base(inner) && !matches!(inner.as_ref(), Expr::Symbol(_)) {
                return None;
            }
            let mut factors = vec![(**inner_exp).clone(), rat_to_expr(&outer)];
            factors.sort();
            Expr::mul(factors)
        }
    };
    Some(Expr::pow((**inner).clone(), combined))
}

/// Folds `b^(log_b(u))` and its scaled, summed forms.
pub(crate) fn fold_log_power(base: &Expr, exponent: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(argument) = direct_log_argument(base, exponent) {
        return Ok(Some(argument));
    }
    if let Some(folded) = scaled_log_power(base, exponent)? {
        return Ok(Some(folded));
    }
    if let Some(folded) = free_log_power(base, exponent) {
        return Ok(Some(folded));
    }
    if is_e(base)
        && let Some(product) = log_sum_product(exponent)?
    {
        return Ok(Some(product));
    }
    Ok(None)
}

/// `e^(c*ln(b)) -> b^c` and `10^(c*log10(b)) -> b^c` for positive rational `b`.
///
/// Exact for every real `c`; a symbolic or non-positive `b` is left unchanged.
fn free_log_power(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let (coefficient, argument) = coefficient_and_log(base, exponent)?;
    let value = as_rat(&argument).filter(Rat::is_positive)?;
    Some(Expr::pow(rat_to_expr(&value), coefficient))
}

/// Splits an exponent product into one `log_base` term and the remaining coefficient.
fn coefficient_and_log(base: &Expr, exponent: &Expr) -> Option<(Expr, Expr)> {
    if let Some(argument) = log_term_argument(base, exponent) {
        return Some((Expr::int(1), argument));
    }
    let Expr::Mul(factors) = exponent else {
        return None;
    };
    let mut coefficient = Vec::new();
    let mut argument = None;
    for factor in factors {
        if argument.is_none()
            && let Some(value) = log_term_argument(base, factor)
        {
            argument = Some(value);
        } else {
            coefficient.push(factor.clone());
        }
    }
    let coefficient = match coefficient.len() {
        0 => Expr::int(1),
        1 => coefficient.remove(0),
        _ => Expr::mul(coefficient),
    };
    Some((coefficient, argument?))
}

fn direct_log_argument(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let argument = match exponent {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && is_e(base) => &args[0],
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 && is_ten(base) => &args[0],
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[1] == *base && is_valid_log_base(base) =>
        {
            &args[0]
        }
        _ => return None,
    };
    is_valid_log_argument(argument).then(|| argument.clone())
}

/// `b^(k*log_b(u)) -> u^k` for a rational coefficient and integral `k`.
fn scaled_log_power(base: &Expr, exponent: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(factors) = exponent else {
        return Ok(None);
    };
    let mut coefficient = Rat::one();
    let mut log_term = None;
    for factor in factors {
        if let Some(value) = as_rat(factor) {
            coefficient = coefficient.checked_mul(&value).map_err(to_unsupported)?;
        } else if log_term.is_none() {
            log_term = Some(factor);
        } else {
            return Ok(None);
        }
    }
    let Some(argument) = log_term.and_then(|term| log_term_argument(base, term)) else {
        return Ok(None);
    };
    if !coefficient.is_integer() {
        return Ok(None);
    }
    let Some(power) = coefficient.numer().to_i64() else {
        return Ok(None);
    };
    if power.unsigned_abs() > 16 {
        return Ok(None);
    }
    let Ok(power) = i32::try_from(power) else {
        return Ok(None);
    };
    if let Some(value) = as_rat(&argument).filter(Rat::is_positive) {
        let powered = value.checked_pow(power).map_err(to_unsupported)?;
        return Ok(Some(rat_to_expr(&powered)));
    }
    if argument.free_symbols().is_empty() || power < 0 {
        return Ok(None);
    }
    Ok(Some(Expr::pow(argument, Expr::int(i64::from(power)))))
}

fn log_term_argument(base: &Expr, term: &Expr) -> Option<Expr> {
    let argument = match term {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && is_e(base) => &args[0],
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 && is_ten(base) => &args[0],
        Expr::Func(FuncKind::Log, args)
            if args.len() == 2 && args[1] == *base && is_valid_log_base(base) =>
        {
            &args[0]
        }
        _ => return None,
    };
    is_valid_log_argument(argument).then(|| argument.clone())
}

/// `e^(ln(u) + ln(v) + ...) -> u*v*...` for positive rational arguments.
fn log_sum_product(exponent: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Expr::Add(items) = exponent else {
        return Ok(None);
    };
    let mut product = Rat::one();
    for item in items {
        let Some((coefficient, argument)) = log_sum_term(item) else {
            return Ok(None);
        };
        if !coefficient.is_integer() {
            return Ok(None);
        }
        let Some(value) = as_rat(&argument).filter(Rat::is_positive) else {
            return Ok(None);
        };
        let Some(power) = coefficient.numer().to_i64() else {
            return Ok(None);
        };
        let Ok(power) = i32::try_from(power) else {
            return Ok(None);
        };
        product = product
            .checked_mul(&value.checked_pow(power).map_err(to_unsupported)?)
            .map_err(to_unsupported)?;
    }
    Ok(Some(rat_to_expr(&product)))
}

fn log_sum_term(item: &Expr) -> Option<(Rat, Expr)> {
    if let Expr::Func(FuncKind::Ln, args) = item
        && let [argument] = args.as_slice()
    {
        return Some((Rat::one(), argument.clone()));
    }
    let Expr::Mul(factors) = item else {
        return None;
    };
    let mut coefficient = Rat::one();
    let mut argument = None;
    for factor in factors {
        if let Some(value) = as_rat(factor) {
            coefficient = coefficient.checked_mul(&value).ok()?;
        } else if argument.is_none() {
            let Expr::Func(FuncKind::Ln, args) = factor else {
                return None;
            };
            let [inner] = args.as_slice() else {
                return None;
            };
            argument = Some(inner.clone());
        } else {
            return None;
        }
    }
    Some((coefficient, argument?))
}

/// `ln(u^k) -> k*ln(|u|)` for even integer `k`, `k*ln(u)` for odd `k`.
pub(crate) fn ln_power(arg: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exponent) = arg else {
        return None;
    };
    let power = as_int(exponent)?.to_i64()?;
    if power == 0 || power.unsigned_abs() > 16 || base.free_symbols().is_empty() {
        return None;
    }
    if contains_imaginary(base) {
        return None;
    }
    let even = power % 2 == 0;
    let inner = if even && !matches!(base.as_ref(), Expr::Func(FuncKind::Abs, _)) {
        Expr::func(FuncKind::Abs, vec![(**base).clone()])
    } else {
        (**base).clone()
    };
    let log = Expr::ln(inner);
    Some(match power {
        1 => log,
        -1 => Expr::mul(vec![Expr::int(-1), log]),
        _ => Expr::mul(vec![Expr::int(power), log]),
    })
}

/// `ln(u*v*...) -> ln(u) + ln(v) + ...` for symbolic factors.
///
/// Only plain symbols, their integer powers and `abs` forms split; numeric
/// factors such as `ln(7x)` stay together so downstream patterns keep working.
pub(crate) fn ln_product(arg: &Expr) -> Option<Expr> {
    let Expr::Mul(factors) = arg else {
        return None;
    };
    if factors.len() < 2 || factors.len() > 8 {
        return None;
    }
    let mut terms = Vec::with_capacity(factors.len());
    for factor in factors {
        if !is_simple_log_factor(factor) {
            return None;
        }
        terms.push(ln_factor(factor));
    }
    (terms.len() >= 2).then(|| Expr::add(terms))
}

fn is_simple_log_factor(factor: &Expr) -> bool {
    match factor {
        Expr::Symbol(_) => true,
        Expr::Func(FuncKind::Abs, args) => args.len() == 1 && is_simple_log_factor(&args[0]),
        Expr::Pow(base, exponent) => {
            matches!(base.as_ref(), Expr::Symbol(_)) && as_int(exponent).is_some()
        }
        _ => false,
    }
}

fn ln_factor(factor: &Expr) -> Expr {
    if let Some(folded) = ln_power(factor) {
        return folded;
    }
    match factor {
        Expr::Const(MathConst::E) => Expr::int(1),
        Expr::Pow(base, exponent) if is_e(base) => (**exponent).clone(),
        _ => Expr::ln(factor.clone()),
    }
}

fn is_ten(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.to_i64() == Some(10))
}

fn is_e(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E))
}

fn is_valid_log_base(base: &Expr) -> bool {
    matches!(base, Expr::Const(MathConst::E | MathConst::Pi))
        || as_rat(base).is_some_and(|value| value.is_positive() && !value.is_one())
}

fn is_valid_log_argument(argument: &Expr) -> bool {
    if !argument.free_symbols().is_empty() {
        return true;
    }
    matches!(argument, Expr::Const(MathConst::E | MathConst::Pi))
        || as_rat(argument).is_some_and(|v| v.is_positive())
}

fn is_nonnegative_const(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E | MathConst::Pi))
        || as_rat(expr).is_some_and(|value| !value.is_negative())
}

fn is_even_int(value: &crate::num::Int) -> bool {
    value
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero())
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}
