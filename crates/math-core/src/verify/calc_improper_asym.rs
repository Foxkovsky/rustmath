//! Exact asymptotic-zero certificates for improper integral endpoints
//! (`e^(-c*x) * B(x) -> 0` as `x -> +inf` and `c * x^p * (ln x)^k -> 0` as `x -> 0+`).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::{diff, exact_eval, m4_support};

/// Certifies `e^(-c*x) * B(x) -> 0` as `x -> +inf` where `c > 0` and `B(x)` is bounded
/// (combinations of constants and `sin`/`cos` of total real polynomials).
pub(super) fn is_damped_exp_trig_zero(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    let mut has_decay = false;
    for item in items {
        if is_decaying_exp(item, var) {
            has_decay = true;
        } else if !is_bounded_trig(item, var, 0) {
            return false;
        }
    }
    has_decay
}

fn is_decaying_exp(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Pow(base, exp) = expr else {
        return false;
    };
    let exponent = if matches!(base.as_ref(), Expr::Const(MathConst::E)) {
        exp.as_ref().clone()
    } else if let Expr::Pow(inner, inner_exp) = base.as_ref()
        && matches!(inner.as_ref(), Expr::Const(MathConst::E))
        && let Some(outer) = exact_eval::constant_rational(exp)
    {
        Expr::mul(vec![
            if outer.is_integer() {
                Expr::Int(outer.numer())
            } else {
                Expr::Rat(outer)
            },
            inner_exp.as_ref().clone(),
        ])
    } else {
        return false;
    };
    if !is_total_real_poly(&exponent, var, 0) {
        return false;
    }
    let Ok(d) = diff::differentiate(&exponent, var) else {
        return false;
    };
    d.free_symbols().is_empty() && m4_support::sign_of(&d) == Some(Ordering::Less)
}

fn is_bounded_trig(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            is_total_real_poly(&args[0], var, 0)
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_bounded_trig(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e).is_some_and(|r| r.is_integer() && !r.is_negative())
                && is_bounded_trig(b, var, depth + 1)
        }
        _ => false,
    }
}

fn is_total_real_poly(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_total_real_poly(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e).is_some_and(|r| r.is_integer() && !r.is_negative())
                && is_total_real_poly(b, var, depth + 1)
        }
        _ => false,
    }
}

/// Certifies `c * x^p * (ln x)^k -> 0` as `x -> 0+` for `p > 0`, integer `k >= 0`.
pub(super) fn is_pow_log_zero_at_zero(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    let mut power = Rat::zero();
    let mut has_log = false;
    for item in items {
        if !item.free_symbols().contains(var) {
            if !super::rat_interval::is_finite_real_const(item, 0) {
                return false;
            }
            continue;
        }
        match item {
            Expr::Symbol(s) if s == var => {
                let Ok(next) = power.checked_add(&Rat::one()) else {
                    return false;
                };
                power = next;
            }
            Expr::Func(FuncKind::Sqrt, args)
                if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
            {
                let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2)) else {
                    return false;
                };
                let Ok(next) = power.checked_add(&half) else {
                    return false;
                };
                power = next;
            }
            Expr::Pow(base, exp) if base.as_ref() == &Expr::Symbol(var.clone()) => {
                let Some(r) = exact_eval::constant_rational(exp) else {
                    return false;
                };
                let Ok(next) = power.checked_add(&r) else {
                    return false;
                };
                power = next;
            }
            Expr::Func(FuncKind::Ln, args)
                if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
            {
                has_log = true;
            }
            Expr::Pow(base, exp)
                if matches!(
                    base.as_ref(),
                    Expr::Func(FuncKind::Ln, args)
                        if args.len() == 1 && args[0] == Expr::Symbol(var.clone())
                ) && exact_eval::constant_rational(exp)
                    .is_some_and(|r| r.is_integer() && r.is_positive()) =>
            {
                has_log = true;
            }
            _ => return false,
        }
    }
    has_log && power.is_positive()
}
