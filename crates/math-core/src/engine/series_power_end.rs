//! Endpoint convergence analysis and shared factor helpers for extended power series.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::series_conv::{int_value, rat_value};
use super::series_power_ext::ratio_limit_parts;

pub(super) fn endpoint_converges(term: &Expr, var: &SymbolId, lower: i64) -> Option<bool> {
    let (is_alt, mag) = strip_sign_and_exp(term, var)?;
    if mag.has_factorial {
        return factorial_endpoint_diverges(term, var, lower).then_some(false);
    }
    if mag.exp_base != Rat::one() {
        return Some(mag.exp_base < Rat::one());
    }
    let body = combine_mul(mag.rest);
    if let Some(res) = rational_endpoint(&body, var, lower, is_alt) {
        return Some(res);
    }
    if let Some(res) = fractional_power_endpoint(&body, var, lower, is_alt) {
        return Some(res);
    }
    log_endpoint(&body, var, lower, is_alt)
}

struct MagFactors {
    exp_base: Rat,
    has_factorial: bool,
    rest: Vec<Expr>,
}

fn strip_sign_and_exp(term: &Expr, var: &SymbolId) -> Option<(bool, MagFactors)> {
    let mut factors = Vec::new();
    flatten_mul(term, &mut factors);
    let (mut alt_parity, mut exp_base, mut has_fact) = (0i64, Rat::one(), false);
    let mut rest = Vec::new();
    for f in &factors {
        if !f.free_symbols().contains(var) {
            if const_rat(f).is_some_and(|r| r.is_zero()) {
                return None;
            }
            continue;
        }
        if let Some((base, p)) = peel_int_pow(f)
            && let Expr::Pow(b, e) = base
            && !b.free_symbols().contains(var)
            && let Some((slope, _)) = linear_int_exp(e, var)
        {
            let bv = const_rat(b)?;
            if bv.is_zero() {
                return None;
            }
            let eff = slope.checked_mul(p)?;
            if bv.is_negative() && eff % 2 != 0 {
                alt_parity += 1;
            }
            let eff_i32 = i32::try_from(eff).ok()?;
            exp_base = exp_base
                .checked_mul(&bv.abs().checked_pow(eff_i32).ok()?)
                .ok()?;
            continue;
        }
        if contains_factorial(f) {
            has_fact = true;
        }
        rest.push(f.clone());
    }
    Some((
        alt_parity % 2 != 0,
        MagFactors {
            exp_base,
            has_factorial: has_fact,
            rest,
        },
    ))
}

fn factorial_endpoint_diverges(term: &Expr, var: &SymbolId, lower: i64) -> bool {
    let Some((c_rat, num, den)) = ratio_limit_parts(term, var, lower) else {
        return false;
    };
    let Ok(scaled_num) = num.checked_mul(&UniPoly::constant(c_rat)) else {
        return false;
    };
    let Ok(diff) = scaled_num.checked_sub(&den) else {
        return false;
    };
    poly_nonneg_from(&diff, lower) && poly_pos_from(&den, lower)
}

fn rational_endpoint(body: &Expr, var: &SymbolId, lower: i64, is_alt: bool) -> Option<bool> {
    let form = extract_rational(&canon(body).ok()?, var).ok()??;
    if form.numer.is_zero() || form.denom.is_zero() {
        return None;
    }
    let nd = form.numer.degree()?;
    let dd = form.denom.degree()?;
    if dd <= nd {
        return Some(false);
    }
    if dd - nd >= 2 {
        return Some(true);
    }
    if !is_alt {
        return Some(false);
    }
    let lead_neg =
        form.numer.leading_coeff()?.is_negative() ^ form.denom.leading_coeff()?.is_negative();
    let abs_body = if lead_neg {
        Expr::mul(vec![Expr::int(-1), body.clone()])
    } else {
        body.clone()
    };
    super::series_power::decreasing(&abs_body, var, lower).then_some(true)
}

fn fractional_power_endpoint(
    body: &Expr,
    var: &SymbolId,
    lower: i64,
    is_alt: bool,
) -> Option<bool> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut found: Option<Rat> = None;
    for f in &factors {
        if !f.free_symbols().contains(var) {
            continue;
        }
        let (base, exp) = peel_rat_pow(f)?;
        let poly = UniPoly::from_expr(base, var).ok()??;
        if poly.degree() != Some(1)
            || !poly.coeff(1).is_positive()
            || !poly
                .eval_rat(&Rat::from_i64(lower))
                .is_ok_and(|v| v.is_positive())
            || found.is_some()
        {
            return None;
        }
        found = Some(exp);
    }
    let p = found?.neg_val();
    if !p.is_positive() {
        Some(false)
    } else if p > Rat::one() {
        Some(true)
    } else {
        Some(is_alt)
    }
}

fn log_endpoint(body: &Expr, var: &SymbolId, lower: i64, is_alt: bool) -> Option<bool> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let (mut n_pow, mut ln_pow, mut ln_ok) = (0i64, 0i64, false);
    for f in &factors {
        if !f.free_symbols().contains(var) {
            continue;
        }
        let (base, p) = peel_int_pow(f)?;
        if matches!(base, Expr::Symbol(s) if s == var) {
            n_pow = n_pow.checked_add(p)?;
        } else if let Expr::Func(FuncKind::Ln, args) = base
            && args.len() == 1
            && let Ok(Some(poly)) = UniPoly::from_expr(&args[0], var)
            && poly.degree() == Some(1)
            && poly.coeff(1).is_positive()
            && poly.eval_rat(&Rat::from_i64(lower)).is_ok_and(|v| {
                if p > 0 {
                    v >= Rat::one()
                } else {
                    v > Rat::one()
                }
            })
        {
            ln_pow = ln_pow.checked_add(p)?;
            ln_ok = true;
        } else {
            return None;
        }
    }
    if !ln_ok {
        return None;
    }
    match (n_pow, ln_pow) {
        (0, -1) => Some(is_alt),
        (-1, 1) if lower >= 1 => Some(is_alt),
        (-1, -2) if lower >= 2 => Some(true),
        _ => None,
    }
}

fn poly_nonneg_from(poly: &UniPoly, start: i64) -> bool {
    shift_poly(poly, &Rat::from_i64(start))
        .is_some_and(|p| p.coeffs().iter().all(|c| !c.is_negative()))
}

fn poly_pos_from(poly: &UniPoly, start: i64) -> bool {
    shift_poly(poly, &Rat::from_i64(start)).is_some_and(|p| {
        p.coeffs().iter().all(|c| !c.is_negative()) && p.coeffs().iter().any(Rat::is_positive)
    })
}

fn shift_poly(poly: &UniPoly, shift: &Rat) -> Option<UniPoly> {
    let lin = UniPoly::from_coeffs(vec![shift.clone(), Rat::one()]).ok()?;
    let (mut acc, mut pow) = (
        UniPoly::constant(Rat::zero()),
        UniPoly::constant(Rat::one()),
    );
    for c in poly.coeffs() {
        acc = acc
            .checked_add(&pow.checked_mul(&UniPoly::constant(c.clone())).ok()?)
            .ok()?;
        pow = pow.checked_mul(&lin).ok()?;
    }
    Some(acc)
}

pub(super) fn linear_int_exp(exp: &Expr, var: &SymbolId) -> Option<(i64, i64)> {
    let poly = UniPoly::from_expr(exp, var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_integer() || !poly.coeff(0).is_integer() {
        return None;
    }
    Some((
        poly.coeff(1).numer().to_i64()?,
        poly.coeff(0).numer().to_i64()?,
    ))
}

pub(super) fn peel_int_pow(mut expr: &Expr) -> Option<(&Expr, i64)> {
    let mut acc = 1i64;
    while let Expr::Pow(b, e) = expr {
        let Some(p) = int_value(e) else { break };
        acc = acc.checked_mul(p)?;
        expr = b.as_ref();
    }
    Some((expr, acc))
}

pub(super) fn peel_rat_pow(mut expr: &Expr) -> Option<(&Expr, Rat)> {
    let mut acc = Rat::one();
    loop {
        match expr {
            Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
                let half = Rat::from_i64(1).checked_div(&Rat::from_i64(2)).ok()?;
                acc = acc.checked_mul(&half).ok()?;
                expr = &args[0];
            }
            Expr::Pow(b, e) => {
                let Some(p) = rat_value(e) else { break };
                acc = acc.checked_mul(&p).ok()?;
                expr = b.as_ref();
            }
            _ => break,
        }
    }
    Some((expr, acc))
}

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    rat_value(expr).or_else(|| canon(expr).ok().and_then(|c| rat_value(&c)))
}

fn contains_factorial(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Factorial, _)) || expr.any_child(contains_factorial)
}

pub(super) fn flatten_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul(i, out)),
        Expr::Pow(base, exp) if int_value(exp).is_some() => {
            if let Expr::Mul(items) = base.as_ref() {
                let k = int_value(exp).unwrap_or(1);
                for item in items {
                    let lifted = if k == 1 {
                        item.clone()
                    } else {
                        Expr::pow(item.clone(), Expr::int(k))
                    };
                    flatten_mul(&lifted, out);
                }
            } else {
                out.push(expr.clone());
            }
        }
        other => out.push(other.clone()),
    }
}

pub(super) fn combine_mul(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}
