//! Independent reductions for nested powers and repeated products.

use crate::ast::{Expr, MathConst};
use crate::num::Rat;

const MAX_DEPTH: usize = 64;

/// Reduces `(u^m)^n -> u^(m*n)` for an integer `n`, preserving real-domain validity.
pub(crate) fn nested_power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let Expr::Pow(inner, inner_exp) = base else {
        return None;
    };
    let outer = super::exact_eval::constant_rational(exponent)?;
    if !outer.is_integer() || outer.is_zero() {
        return None;
    }
    if outer.is_negative() {
        if !inner.free_symbols().is_empty()
            && !super::exact_eval::constant_rational(inner_exp)
                .is_some_and(|v| v.is_integer() && v.is_positive())
        {
            return None;
        }
        if super::exact_eval::constant_rational(inner).is_some_and(|v| v.is_zero()) {
            return None;
        }
    }
    if let Some(value) = super::exact_eval::constant_rational(inner_exp) {
        if value.is_negative()
            && super::exact_eval::constant_rational(inner).is_some_and(|v| v.is_zero())
        {
            return None;
        }
        if is_even_denom(&value) && inner.free_symbols().is_empty() && !is_nonneg_const(inner) {
            return None;
        }
        let combined = value.checked_mul(&outer).ok()?;
        if combined.is_one() {
            return Some((**inner).clone());
        }
        return Some(Expr::pow((**inner).clone(), rat_to_expr(&combined)));
    }
    if inner.free_symbols().is_empty() && !super::exact_eval::is_provably_positive_const(inner) {
        return None;
    }
    let mut factors = vec![(**inner_exp).clone(), rat_to_expr(&outer)];
    factors.sort();
    Some(Expr::pow((**inner).clone(), Expr::mul(factors)))
}

/// Reduces `u^a * u^a -> u^(2a)` and `u^(1/2) * u^(1/2) -> u`.
pub(crate) fn power_product_reduction(items: &[Expr]) -> Option<Expr> {
    let mut flat = Vec::new();
    if !flatten_mul_refs_in(items, &mut flat, 0) {
        return None;
    }
    let mut base: Option<&Expr> = None;
    let mut exponents: Vec<&Expr> = Vec::new();
    for item in flat {
        let Expr::Pow(item_base, item_exp) = item else {
            return None;
        };
        match base {
            Some(existing) if existing == item_base.as_ref() => {}
            Some(_) => return None,
            None => base = Some(item_base),
        }
        exponents.push(item_exp);
    }
    if exponents.len() < 2 {
        return None;
    }
    let first = exponents[0];
    if !exponents.iter().all(|item| *item == first) {
        return None;
    }
    let base = base?;
    if let Some(value) = super::exact_eval::constant_rational(first) {
        if value.is_negative() && !base.free_symbols().is_empty() {
            return None;
        }
        if is_even_denom(&value) && base.free_symbols().is_empty() && !is_nonneg_const(base) {
            return None;
        }
        let mut total = Rat::zero();
        for _ in &exponents {
            total = total.checked_add(&value).ok()?;
        }
        return Some(rat_power(base, &total));
    }
    if base.free_symbols().is_empty() && !super::exact_eval::is_provably_positive_const(base) {
        return None;
    }
    let count = i64::try_from(exponents.len()).ok()?;
    Some(Expr::pow(
        base.clone(),
        Expr::mul(vec![Expr::int(count), first.clone()]),
    ))
}

fn is_even_denom(value: &Rat) -> bool {
    value
        .denom()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero())
}

fn is_nonneg_const(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E | MathConst::Pi))
        || super::exact_eval::as_rat(expr).is_some_and(|v| !v.is_negative())
}

fn rat_power(base: &Expr, power: &Rat) -> Expr {
    if power.is_one() {
        base.clone()
    } else {
        Expr::pow(base.clone(), rat_to_expr(power))
    }
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn flatten_mul_refs_in<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    for item in items {
        match item {
            Expr::Mul(nested) => {
                if !flatten_mul_refs_in(nested, out, depth + 1) {
                    return false;
                }
            }
            other => out.push(other),
        }
    }
    true
}
