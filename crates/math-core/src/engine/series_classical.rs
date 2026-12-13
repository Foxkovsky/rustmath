//! Exact closed forms for classical convergent series shapes.
//!
//! Conservative: only rational coefficients and exact index matches emit a
//! sum, and every emitted value has an independent certificate in `verify`.
#![forbid(unsafe_code)]

use crate::ast::{ConvergenceVerdict, Expr, FuncKind, MathConst, SeriesTestKind, SymbolId};
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::limits_helpers::rat_expr;
use super::series_conv::{ConvResult, absolute, npow, rat_value};

/// Largest lower bound whose leading terms are subtracted explicitly.
const MAX_SHIFT: i64 = 8;

/// Runs the classical-sum battery before the generic detectors.
pub(crate) fn classical_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    p_two_term(body, var, lower)
        .or_else(|| factorial_term(body, var, lower))
        .or_else(|| arithmetico_geometric_term(body, var, lower))
}

/// `sum_{n=1}^inf 1/n^2` and `sum_{n=1}^inf 1/(2n-1)^2`.
fn p_two_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    if lower != 1 {
        return None;
    }
    let form = extract_rational(body, var).ok()??;
    if form.numer.degree() != Some(0) || form.denom.degree() != Some(2) {
        return None;
    }
    let coefficient = form.numer.coeff(0);
    let denom = &form.denom;
    if denom.coeff(0).is_zero() && denom.coeff(1).is_zero() {
        let sixth = Rat::one().checked_div(&Rat::from_i64(6)).ok()?;
        let scale = coefficient.checked_mul(&sixth).ok()?;
        return Some(absolute(SeriesTestKind::PSeries, Some(pi_squared(&scale))));
    }
    let quarter = Rat::one().checked_div(&Rat::from_i64(4)).ok()?;
    if coefficient.is_positive() && denom.coeff(0) == quarter && denom.coeff(1) == Rat::from_i64(-1)
    {
        let half = Rat::one().checked_div(&Rat::from_i64(2)).ok()?;
        let scale = coefficient.checked_mul(&half).ok()?;
        return Some(ConvResult {
            verdict: ConvergenceVerdict::ConvergesAbsolutely,
            test: SeriesTestKind::LimitComparison,
            sum: Some(pi_squared(&scale)),
            comparison: Some(npow(var, -2)),
        });
    }
    None
}

fn pi_squared(scale: &Rat) -> Expr {
    Expr::mul(vec![
        rat_expr(scale),
        Expr::pow(Expr::constant(MathConst::Pi), Expr::int(2)),
    ])
}

/// `sum_{n=0}^inf 1/n! = e` and `sum_{n=1}^inf 1/n! = e - 1`.
fn factorial_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    let shift = match lower {
        0 => 0,
        1 => 1,
        _ => return None,
    };
    let mut coefficient = Rat::one();
    let mut seen = false;
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    for factor in factors {
        if !factor.free_symbols().contains(var) {
            coefficient = coefficient.checked_mul(&rat_value(factor)?).ok()?;
            continue;
        }
        if seen || !is_inverse_factorial(factor, var) {
            return None;
        }
        seen = true;
    }
    if !seen || !coefficient.is_positive() {
        return None;
    }
    let e = Expr::constant(MathConst::E);
    let value = if shift == 0 {
        e
    } else {
        Expr::add(vec![e, Expr::int(-1)])
    };
    Some(absolute(
        SeriesTestKind::RatioTest,
        Some(scale_expr(&coefficient, value)),
    ))
}

fn is_inverse_factorial(factor: &Expr, var: &SymbolId) -> bool {
    let Expr::Pow(base, exponent) = factor else {
        return false;
    };
    rat_value(exponent) == Some(Rat::from_i64(-1))
        && matches!(base.as_ref(), Expr::Func(FuncKind::Factorial, args)
            if args.len() == 1 && matches!(&args[0], Expr::Symbol(name) if name == var))
}

fn scale_expr(coefficient: &Rat, value: Expr) -> Expr {
    if coefficient.is_one() {
        value
    } else {
        Expr::mul(vec![rat_expr(coefficient), value])
    }
}

/// `sum_{n>=lower} (a n^2 + b n + c) r^n` for a positive rational `|r| < 1`.
fn arithmetico_geometric_term(body: &Expr, var: &SymbolId, lower: i64) -> Option<ConvResult> {
    if !(0..=MAX_SHIFT).contains(&lower) {
        return None;
    }
    let mut ratio = None;
    let mut polynomial_factors = vec![Expr::int(1)];
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    for factor in factors {
        if factor.free_symbols().contains(var)
            && let Some(value) = geometric_ratio(factor, var)
        {
            if ratio.replace(value).is_some() {
                return None;
            }
            continue;
        }
        polynomial_factors.push(factor.clone());
    }
    let ratio = ratio?;
    let gap = Rat::one().checked_sub(&ratio).ok()?;
    if !ratio.is_positive() || !gap.is_positive() {
        return None;
    }
    let polynomial = UniPoly::from_expr(&Expr::mul(polynomial_factors), var).ok()??;
    if !matches!(polynomial.degree(), Some(1 | 2)) {
        return None;
    }
    let total = shifted_value(&polynomial, &ratio, lower)?;
    Some(absolute(SeriesTestKind::RatioTest, Some(rat_expr(&total))))
}

/// Exact value at `n = 0` minus the first `lower` terms.
fn shifted_value(polynomial: &UniPoly, ratio: &Rat, lower: i64) -> Option<Rat> {
    let denominator = Rat::one().checked_sub(ratio).ok()?;
    let inverse = denominator.checked_recip().ok()?;
    let inverse2 = inverse.checked_mul(&inverse).ok()?;
    let inverse3 = inverse2.checked_mul(&inverse).ok()?;
    let (quadratic, linear, constant) = (
        polynomial.coeff(2),
        polynomial.coeff(1),
        polynomial.coeff(0),
    );
    let mut total = constant.checked_mul(&inverse).ok()?;
    let linear_part = linear
        .checked_mul(ratio)
        .ok()?
        .checked_mul(&inverse2)
        .ok()?;
    total = total.checked_add(&linear_part).ok()?;
    let one_plus = Rat::one().checked_add(ratio).ok()?;
    let quadratic_part = quadratic
        .checked_mul(ratio)
        .ok()?
        .checked_mul(&one_plus)
        .ok()?
        .checked_mul(&inverse3)
        .ok()?;
    total = total.checked_add(&quadratic_part).ok()?;
    for index in 0..lower {
        let point = Rat::from_i64(index);
        let growth = ratio.checked_pow(i32::try_from(index).ok()?).ok()?;
        let term = polynomial
            .eval_rat(&point)
            .ok()?
            .checked_mul(&growth)
            .ok()?;
        total = total.checked_sub(&term).ok()?;
    }
    Some(total)
}

/// Constant ratio of `r^(k*n)` with `r` a positive rational.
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

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul(item, out);
            }
        }
        other => out.push(other),
    }
}
