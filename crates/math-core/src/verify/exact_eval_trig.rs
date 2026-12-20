//! Exact trig values at the origin, shared by the independent verifier.
//!
//! Only exact zero arguments are folded; every other argument stays opaque so
//! the verifier never guesses a numeric value.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind};

use super::exact_eval::constant_expr_value;

/// Folds `sin(0)`, `cos(0)`, `tan(0)`, inverse-trig exact identities, and exact `sign(c)`.
pub(crate) fn origin_reduction(kind: FuncKind, args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Some(inv) = trig_of_inverse_reduction(kind, argument) {
        return Some(inv);
    }
    let value = constant_expr_value(argument)?;
    let zero = value.is_zero();
    match kind {
        FuncKind::Sin
        | FuncKind::Tan
        | FuncKind::Sinh
        | FuncKind::Tanh
        | FuncKind::Asin
        | FuncKind::Atan => zero.then(|| Expr::int(0)),
        FuncKind::Cos | FuncKind::Cosh => zero.then(|| Expr::int(1)),
        FuncKind::Sign => value.sign_real().ok().map(|ord| {
            Expr::int(match ord {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            })
        }),
        _ => None,
    }
}

fn trig_of_inverse_reduction(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    let Expr::Func(inner, inner_args) = argument else {
        return None;
    };
    let [u] = inner_args.as_slice() else {
        return None;
    };
    let val = constant_expr_value(u)?;
    let one = crate::canon::surd::QuadSurd::from_rat(&crate::num::Rat::one());
    let abs_sq = val.checked_mul(&val).ok()?;
    let ge_one = abs_sq.cmp_real(&one).ok()? != Ordering::Less;
    let le_one = abs_sq.cmp_real(&one).ok()? != Ordering::Greater;
    match (kind, inner) {
        (FuncKind::Cos, FuncKind::Asec) | (FuncKind::Sin, FuncKind::Acsc) if ge_one => {
            Some(one.checked_div(&val).ok()?.to_expr())
        }
        (FuncKind::Cos, FuncKind::Acos) | (FuncKind::Sin, FuncKind::Asin) if le_one => {
            Some(val.to_expr())
        }
        (FuncKind::Tan, FuncKind::Atan) | (FuncKind::Cot, FuncKind::Acot) => Some(val.to_expr()),
        _ => None,
    }
}
