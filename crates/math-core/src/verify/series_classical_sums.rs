//! Independent closed forms for the classical convergent series shapes.
//!
//! The engine has its own detectors; this module recomputes every value from
//! the body by a separate code path and fails closed on anything else.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::m4_support::{int_value, rat_value};
use super::numeric_eval::rat_expr;
use super::series_verify::SumParts;

/// Recomputes an exact classical sum for `parts`, or `None`.
pub(super) fn classical_sum(parts: &SumParts) -> Option<Expr> {
    let lower = int_value(&parts.lower)?;
    inverse_square_sum(&parts.body, &parts.var, lower)
        .or_else(|| inverse_factorial_sum(&parts.body, &parts.var, lower))
        .or_else(|| arithmetico_geometric_sum(&parts.body, &parts.var, lower))
}

fn inverse_square_sum(body: &Expr, var: &SymbolId, lower: i64) -> Option<Expr> {
    if lower != 1 {
        return None;
    }
    let form = extract_rational(body, var).ok()??;
    if has_rational_pole_from(&form, var, lower)
        || form.numer.degree() != Some(0)
        || form.denom.degree() != Some(2)
    {
        return None;
    }
    let coefficient = form.numer.coeff(0);
    let denom = &form.denom;
    let sixth = Rat::one().checked_div(&Rat::from_i64(6)).ok()?;
    let half = Rat::one().checked_div(&Rat::from_i64(2)).ok()?;
    let quarter = Rat::one().checked_div(&Rat::from_i64(4)).ok()?;
    let base = if denom.coeff(0).is_zero() && denom.coeff(1).is_zero() {
        sixth
    } else if denom.coeff(0) == quarter && denom.coeff(1) == Rat::from_i64(-1) {
        half
    } else {
        return None;
    };
    let scale = coefficient.checked_mul(&base).ok()?;
    Some(Expr::mul(vec![
        Expr::pow(Expr::constant(MathConst::Pi), Expr::int(2)),
        rat_expr(&scale),
    ]))
}

fn inverse_factorial_sum(body: &Expr, var: &SymbolId, lower: i64) -> Option<Expr> {
    let shifted = match lower {
        0 => false,
        1 => true,
        _ => return None,
    };
    let mut coefficient = Rat::one();
    let mut count = 0usize;
    let mut factors = Vec::new();
    if !flatten(body, &mut factors, 0) {
        return None;
    }
    for factor in factors {
        if !factor.free_symbols().contains(var) {
            coefficient = coefficient.checked_mul(&rat_value(factor)?).ok()?;
            continue;
        }
        count = count.checked_add(1)?;
        if !is_inverse_factorial(factor, var) {
            return None;
        }
    }
    if count != 1 || !coefficient.is_positive() {
        return None;
    }
    let e = Expr::constant(MathConst::E);
    let value = if shifted {
        Expr::add(vec![e, Expr::int(-1)])
    } else {
        e
    };
    Some(if coefficient.is_one() {
        value
    } else {
        Expr::mul(vec![rat_expr(&coefficient), value])
    })
}

fn is_inverse_factorial(factor: &Expr, var: &SymbolId) -> bool {
    let Expr::Pow(base, exponent) = factor else {
        return false;
    };
    if rat_value(exponent) != Some(Rat::from_i64(-1)) {
        return false;
    }
    let Expr::Func(FuncKind::Factorial, args) = base.as_ref() else {
        return false;
    };
    args.len() == 1 && matches!(&args[0], Expr::Symbol(name) if name == var)
}

fn arithmetico_geometric_sum(body: &Expr, var: &SymbolId, lower: i64) -> Option<Expr> {
    if !(0..=8).contains(&lower) {
        return None;
    }
    let mut ratio = None;
    let mut remaining = vec![Expr::int(1)];
    let mut factors = Vec::new();
    if !flatten(body, &mut factors, 0) {
        return None;
    }
    for factor in factors {
        if factor.free_symbols().contains(var)
            && let Some(value) = geometric_ratio(factor, var)
        {
            if ratio.is_some() {
                return None;
            }
            ratio = Some(value);
            continue;
        }
        remaining.push(factor.clone());
    }
    let ratio = ratio?;
    let gap = Rat::one().checked_sub(&ratio).ok()?;
    if !ratio.is_positive() || !gap.is_positive() {
        return None;
    }
    let polynomial = UniPoly::from_expr(&Expr::mul(remaining), var).ok()??;
    if !matches!(polynomial.degree(), Some(1 | 2)) {
        return None;
    }
    Some(rat_expr(&closed_value(&polynomial, &ratio, lower)?))
}

fn closed_value(polynomial: &UniPoly, ratio: &Rat, lower: i64) -> Option<Rat> {
    let gap = Rat::one().checked_sub(ratio).ok()?;
    let first = gap.checked_recip().ok()?;
    let second = first.checked_mul(&first).ok()?;
    let third = second.checked_mul(&first).ok()?;
    let mut total = polynomial.coeff(0).checked_mul(&first).ok()?;
    let linear = polynomial
        .coeff(1)
        .checked_mul(ratio)
        .ok()?
        .checked_mul(&second)
        .ok()?;
    total = total.checked_add(&linear).ok()?;
    let one_plus = Rat::one().checked_add(ratio).ok()?;
    let quadratic = polynomial
        .coeff(2)
        .checked_mul(ratio)
        .ok()?
        .checked_mul(&one_plus)
        .ok()?
        .checked_mul(&third)
        .ok()?;
    total = total.checked_add(&quadratic).ok()?;
    for step in 0..lower {
        let point = Rat::from_i64(step);
        let growth = ratio.checked_pow(i32::try_from(step).ok()?).ok()?;
        let term = polynomial
            .eval_rat(&point)
            .ok()?
            .checked_mul(&growth)
            .ok()?;
        total = total.checked_sub(&term).ok()?;
    }
    Some(total)
}

fn geometric_ratio(factor: &Expr, var: &SymbolId) -> Option<Rat> {
    let Expr::Pow(base, exponent) = factor else {
        return None;
    };
    let (base, exponent) = match base.as_ref() {
        Expr::Pow(inner_base, inner_exp) if !exponent.free_symbols().contains(var) => {
            let outer = rat_value(exponent)?;
            if !outer.is_integer() {
                return None;
            }
            (
                inner_base.as_ref(),
                Expr::mul(vec![inner_exp.as_ref().clone(), exponent.as_ref().clone()]),
            )
        }
        _ => (base.as_ref(), exponent.as_ref().clone()),
    };
    let base = rat_value(base)?;
    if !base.is_positive() {
        return None;
    }
    let slope = UniPoly::from_expr(&exponent, var).ok()??;
    if slope.degree() != Some(1) || !slope.coeff(0).is_zero() || !slope.coeff(1).is_integer() {
        return None;
    }
    let power = i32::try_from(slope.coeff(1).numer().to_i64()?).ok()?;
    if power == 0 || power.unsigned_abs() > 4 {
        return None;
    }
    let ratio = base.checked_pow(power).ok()?;
    ratio.is_positive().then_some(ratio)
}

/// True when a series summand has a rational or lower-bound pole on `[lower, oo)`.
pub(super) fn body_has_pole_from(body: &Expr, var: &SymbolId, lower: i64) -> bool {
    body_has_pole_on(body, var, lower, None)
}

/// True when a series summand has a rational, domain, or lower-bound pole on `[lower, upper]`.
pub(super) fn body_has_pole_on(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: Option<i64>,
) -> bool {
    if let Ok(Some(form)) = crate::poly::rational::extract_rational(body, var)
        && has_rational_pole_on(&form, var, lower, upper)
    {
        return true;
    }
    let at_lower = super::domain_check::substitute_expr(body, var, &Expr::int(lower));
    if at_lower.free_symbols().is_empty()
        && super::domain_check::check_domain(&crate::ast::Domain::real(), &at_lower, &Expr::int(0))
            .is_err()
    {
        return true;
    }
    if let Some(base) = super::series_conv_tests::alternating_base(body, var)
        && let Ok(Some(form)) = crate::poly::rational::extract_rational(&base, var)
        && has_rational_pole_on(&form, var, lower, upper)
    {
        return true;
    }
    let mut required = std::collections::BTreeSet::new();
    super::domain_check::collect_required_with_int_var(
        body,
        crate::ast::BaseSet::Real,
        Some(var),
        &mut required,
    );
    required
        .iter()
        .any(|c| constraint_may_fail_on(c, var, lower, upper))
}

fn constraint_may_fail_on(
    constraint: &crate::ast::Constraint,
    var: &SymbolId,
    lower: i64,
    upper: Option<i64>,
) -> bool {
    use crate::ast::Constraint as C;
    use core::cmp::Ordering;
    match constraint {
        C::NonZero(expr) => {
            if expr.free_symbols().contains(var) {
                !expr_provably_nonzero_on(expr, var, lower, upper)
            } else if expr.free_symbols().is_empty() {
                super::m4_support::sign_of(expr) == Some(Ordering::Equal)
            } else {
                false
            }
        }
        C::Positive(expr) => {
            if expr.free_symbols().contains(var) {
                !expr_provably_sign_on(expr, var, lower, upper, true)
            } else if expr.free_symbols().is_empty() {
                super::m4_support::sign_of(expr).is_some_and(|s| s != Ordering::Greater)
            } else {
                false
            }
        }
        C::NonNegative(expr) => {
            if expr.free_symbols().contains(var) {
                !expr_provably_sign_on(expr, var, lower, upper, false)
            } else if expr.free_symbols().is_empty() {
                super::m4_support::sign_of(expr) == Some(Ordering::Less)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn expr_provably_nonzero_on(expr: &Expr, var: &SymbolId, lower: i64, upper: Option<i64>) -> bool {
    if !expr.free_symbols().contains(var) {
        return super::m4_support::sign_of(expr).is_some_and(|s| s != core::cmp::Ordering::Equal);
    }
    if let Ok(Some(poly)) = UniPoly::from_expr(expr, var) {
        return !poly_has_int_root_on(&poly, lower, upper);
    }
    match expr {
        Expr::Mul(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| expr_provably_nonzero_on(item, var, lower, upper))
        }
        Expr::Pow(base, exp) => {
            if !base.free_symbols().contains(var)
                && super::m4_support::sign_of(base).is_some_and(|s| s != core::cmp::Ordering::Equal)
            {
                return true;
            }
            if !exp.free_symbols().contains(var) {
                return expr_provably_nonzero_on(base, var, lower, upper);
            }
            expr_provably_sign_on(base, var, lower, upper, true)
        }
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            let shifted = Expr::add(vec![args[0].clone(), Expr::int(-1)]);
            expr_provably_sign_on(&shifted, var, lower, upper, true)
        }
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            expr_provably_sign_on(&args[0], var, lower, upper, false)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            expr_provably_sign_on(&args[0], var, lower, upper, true)
        }
        _ => false,
    }
}

fn expr_provably_sign_on(
    expr: &Expr,
    var: &SymbolId,
    lower: i64,
    upper: Option<i64>,
    strict: bool,
) -> bool {
    if let Ok(Some(poly)) = UniPoly::from_expr(expr, var) {
        return poly_provably_nonneg_or_pos(&poly, lower, upper, strict);
    }
    if let Ok(Some(form)) = extract_rational(expr, var)
        && !has_rational_pole_on(&form, var, lower, upper)
    {
        return (poly_provably_nonneg_or_pos(&form.numer, lower, upper, strict)
            && poly_provably_nonneg_or_pos(&form.denom, lower, upper, true))
            || (form
                .numer
                .checked_neg()
                .ok()
                .is_some_and(|n| poly_provably_nonneg_or_pos(&n, lower, upper, strict))
                && form
                    .denom
                    .checked_neg()
                    .ok()
                    .is_some_and(|d| poly_provably_nonneg_or_pos(&d, lower, upper, true)));
    }
    if let Expr::Func(FuncKind::Ln, args) = expr
        && args.len() == 1
    {
        let shifted = Expr::add(vec![args[0].clone(), Expr::int(-1)]);
        return expr_provably_sign_on(&shifted, var, lower, upper, strict);
    }
    false
}

fn poly_provably_nonneg_or_pos(
    poly: &UniPoly,
    lower: i64,
    upper: Option<i64>,
    strict: bool,
) -> bool {
    let Ok(at_low) = poly.eval_rat(&Rat::from_i64(lower)) else {
        return false;
    };
    let ok_low = if strict {
        at_low.is_positive()
    } else {
        !at_low.is_negative()
    };
    if !ok_low {
        return false;
    }
    if let Some(hi) = upper
        && poly.eval_rat(&Rat::from_i64(hi)).is_ok_and(|v| {
            if strict {
                !v.is_positive()
            } else {
                v.is_negative()
            }
        })
    {
        return false;
    }
    if poly.degree().unwrap_or(0) == 0 {
        return true;
    }
    if poly.degree() == Some(1) {
        return !poly.coeff(1).is_negative();
    }
    let interior_pos = at_low.is_positive()
        || lower.checked_add(1).is_some_and(|next| {
            poly.eval_rat(&Rat::from_i64(next))
                .is_ok_and(|v| v.is_positive())
        });
    interior_pos
        && match upper {
            Some(hi) => {
                super::sturm::real_root_count_in(poly, &Rat::from_i64(lower), &Rat::from_i64(hi))
                    == Ok(0)
            }
            None => super::sturm::real_root_count_above(poly, &Rat::from_i64(lower)) == Ok(0),
        }
}

/// True when a reduced denominator or canceled guard vanishes at an integer `n >= lower`.
pub(super) fn has_rational_pole_from(
    form: &crate::poly::rational::RationalForm,
    var: &SymbolId,
    lower: i64,
) -> bool {
    has_rational_pole_on(form, var, lower, None)
}

/// True when a reduced denominator or canceled guard vanishes on `[lower, upper]` (or `[lower, oo)`).
pub(super) fn has_rational_pole_on(
    form: &crate::poly::rational::RationalForm,
    var: &SymbolId,
    lower: i64,
    upper: Option<i64>,
) -> bool {
    if poly_has_int_root_on(&form.denom, lower, upper) {
        return true;
    }
    form.guards.iter().any(|expr| {
        UniPoly::from_expr(expr, var)
            .ok()
            .flatten()
            .is_none_or(|poly| poly_has_int_root_on(&poly, lower, upper))
    })
}

pub(super) fn poly_has_int_root_on(poly: &UniPoly, lower: i64, upper: Option<i64>) -> bool {
    let Some(deg) = poly.degree() else {
        return true;
    };
    if deg == 0 {
        return false;
    }
    let low_rat = Rat::from_i64(lower);
    if poly.eval_rat(&low_rat).is_ok_and(|v| v.is_zero()) {
        return true;
    }
    if let Some(hi) = upper
        && poly.eval_rat(&Rat::from_i64(hi)).is_ok_and(|v| v.is_zero())
    {
        return true;
    }
    let Some(roots) = super::interval_roots::roots_of(poly) else {
        let no_real_roots = match upper {
            Some(hi) => {
                super::sturm::real_root_count_in(poly, &low_rat, &Rat::from_i64(hi)) == Ok(0)
            }
            None => super::sturm::real_root_count_above(poly, &low_rat) == Ok(0),
        };
        return !no_real_roots;
    };
    let lower_int = crate::num::Int::from_i64(lower);
    let upper_int = upper.map(crate::num::Int::from_i64);
    roots.into_iter().any(|r| {
        r.b().is_zero()
            && r.a().is_integer()
            && r.a().numer() >= lower_int
            && upper_int.as_ref().is_none_or(|hi| r.a().numer() <= *hi)
    })
}

fn flatten<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match expr {
        Expr::Mul(items) => {
            for item in items {
                if !flatten(item, out, depth + 1) {
                    return false;
                }
            }
            true
        }
        other => {
            out.push(other);
            true
        }
    }
}
