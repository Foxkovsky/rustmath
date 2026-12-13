//! Exact, domain-preserving simplification of `sqrt` radicands.
//!
//! `sqrt(u^(2k)) = |u|^k` and perfect-square radicands are total identities
//! over the reals; product splitting only shrinks the domain, never widens it.

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::eval::{as_int, as_rat, is_positive_const, try_sqrt};

pub(crate) fn canon_sqrt(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    let [radicand] = args else {
        return Ok(None);
    };
    if let Some(folded) = try_sqrt(radicand)? {
        return Ok(Some(folded));
    }
    if let Some(rooted) = square_root_of_power(radicand) {
        return Ok(Some(rooted));
    }
    if let Some(base) = perfect_square_base(radicand) {
        return Ok(Some(Expr::func(FuncKind::Abs, vec![base])));
    }
    if let Expr::Mul(factors) = radicand {
        return Ok(sqrt_of_product(factors));
    }
    Ok(None)
}

/// `sqrt(u^(2k)) = |u|^k`, written as `u^k` when the sign is irrelevant.
fn square_root_of_power(radicand: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exponent) = radicand else {
        return None;
    };
    if contains_imaginary(base) {
        return None;
    }
    let power = as_int(exponent)?
        .to_i64()
        .filter(|n| *n >= 2 && *n % 2 == 0)?
        / 2;
    let rooted = if power == 1 {
        (**base).clone()
    } else {
        Expr::pow((**base).clone(), Expr::int(power))
    };
    if power % 2 == 0 || is_positive_const(base) {
        Some(rooted)
    } else {
        Some(Expr::func(FuncKind::Abs, vec![rooted]))
    }
}

/// Splits `sqrt(prod)` into exact roots of even powers and one radical remainder.
fn sqrt_of_product(factors: &[Expr]) -> Option<Expr> {
    let mut outside = Vec::new();
    let mut inside = Vec::new();
    for factor in factors {
        match square_root_of_power(factor) {
            Some(root) => outside.push(root),
            None => inside.push(factor.clone()),
        }
    }
    if outside.is_empty() || residual_is_negative(&inside) {
        return None;
    }
    if !inside.is_empty() {
        let out_syms: std::collections::BTreeSet<_> =
            outside.iter().flat_map(Expr::free_symbols).collect();
        let shares_var = inside
            .iter()
            .any(|item| item.free_symbols().iter().any(|sym| out_syms.contains(sym)));
        if shares_var && !inside.iter().all(is_positive_const) {
            return None;
        }
        outside.push(Expr::func(FuncKind::Sqrt, vec![product(inside)]));
    }
    Some(Expr::mul(outside))
}

fn residual_is_negative(factors: &[Expr]) -> bool {
    if factors.is_empty() {
        return false;
    }
    let mut sign = 1i8;
    for factor in factors {
        if let Some(value) = as_rat(factor) {
            if value.is_zero() {
                return false;
            }
            if value.is_negative() {
                sign = -sign;
            }
        } else if let Ok(Some(value)) = super::surd::QuadSurd::try_from_expr(factor) {
            match value.sign_real().ok() {
                Some(core::cmp::Ordering::Equal) => return false,
                Some(core::cmp::Ordering::Less) => sign = -sign,
                Some(core::cmp::Ordering::Greater) => {}
                None => return true,
            }
        } else if !is_positive_const(factor) {
            return factor.free_symbols().is_empty();
        }
    }
    sign < 0
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}

fn product(mut factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}

/// Detects a one-variable polynomial radicand that is a perfect square.
fn perfect_square_base(radicand: &Expr) -> Option<Expr> {
    if !matches!(radicand, Expr::Add(_)) || contains_imaginary(radicand) {
        return None;
    }
    let symbols = radicand.free_symbols();
    if symbols.len() != 1 {
        return None;
    }
    let var = symbols.iter().next()?;
    let poly = UniPoly::from_expr(radicand, var).ok().flatten()?;
    let factorization = factor_unipoly(&poly).ok()?;
    if factorization.content != Rat::one() {
        return None;
    }
    let mut base = Vec::new();
    for factor in &factorization.factors {
        if !factor.multiplicity.is_multiple_of(2) {
            return None;
        }
        let root_power = factor.multiplicity / 2;
        let term = factor.poly.to_expr(var);
        base.push(if root_power == 1 {
            term
        } else {
            Expr::pow(term, Expr::int(i64::from(root_power)))
        });
    }
    base.sort();
    match base.len() {
        0 => None,
        1 => base.pop(),
        _ => Some(Expr::mul(base)),
    }
}
