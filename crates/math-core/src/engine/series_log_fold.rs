//! Folds a finite sum of logarithms of positive rational constants.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::num::Rat;

use super::limits_helpers::rat_expr;
use super::series_conv::rat_value;

/// Rewrites `ln(a) + ln(b) + ...` as `ln(a * b * ...)` for positive constants.
pub(crate) fn fold_const_logs(expr: &Expr) -> Option<Expr> {
    let Expr::Add(items) = expr else {
        return None;
    };
    if items.len() < 2 {
        return None;
    }
    let mut product = Rat::one();
    for item in items {
        let Expr::Func(FuncKind::Ln, args) = item else {
            return None;
        };
        let [argument] = args.as_slice() else {
            return None;
        };
        let value = rat_value(argument)?;
        if !value.is_positive() {
            return None;
        }
        product = product.checked_mul(&value).ok()?;
    }
    if product.is_one() {
        return Some(Expr::int(0));
    }
    Some(Expr::ln(rat_expr(&product)))
}
