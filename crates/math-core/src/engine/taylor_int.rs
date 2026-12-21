//! Integral and removable-pole Maclaurin series helpers for `taylor`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::eval::as_rat;
use crate::num::{Int, Rat};

use super::super::taylor_series::Series;
use super::series_of;

pub(super) fn mul_series(items: &[Expr], var: &SymbolId, x0: &Rat, order: usize) -> Option<Series> {
    if x0.is_zero()
        && let Some(series) = half_sqrt_integral_series(items, var, order)
    {
        return Some(series);
    }
    if x0.is_zero() {
        let mut flat = Vec::new();
        flatten_mul_slice(items, &mut flat);
        let mut pole_order: usize = 0;
        let mut rest = Vec::with_capacity(flat.len());
        for item in flat {
            if let Expr::Pow(b, e) = item
                && b.as_ref() == &Expr::Symbol(var.clone())
                && let Some(r) = as_rat(e)
                && r.is_integer()
                && r.is_negative()
                && let Some(k) = r.numer().to_i64().and_then(|v| usize::try_from(-v).ok())
                && k <= 4
            {
                pole_order = pole_order.checked_add(k)?;
            } else {
                rest.push(item.clone());
            }
        }
        if pole_order > 0 && pole_order <= 4 && !rest.is_empty() {
            let numer_expr = if rest.len() == 1 {
                rest.remove(0)
            } else {
                Expr::mul(rest)
            };
            let numer = series_of(&numer_expr, var, x0, order + pole_order)?;
            if (0..pole_order).all(|i| numer.coeff(i).is_zero()) {
                let mut shifted = Series::zero(order + 1);
                for (k, slot) in shifted.coeffs.iter_mut().enumerate().take(order + 1) {
                    *slot = numer.coeff(k + pole_order);
                }
                return Some(shifted);
            }
            return None;
        }
    }
    let count = order + 1;
    items
        .iter()
        .try_fold(Series::constant(Rat::one(), count), |total, item| {
            total.mul(&series_of(item, var, x0, order)?)
        })
}

pub(super) fn integral_series(
    body: &Expr,
    dummy: &SymbolId,
    lo: &Expr,
    hi: &Expr,
    var: &SymbolId,
    x0: &Rat,
    order: usize,
) -> Option<Series> {
    if !x0.is_zero() || lo != &Expr::int(0) || hi != &Expr::Symbol(var.clone()) {
        return None;
    }
    if body.free_symbols().iter().any(|s| s != dummy) {
        return None;
    }
    if order == 0 {
        return Some(Series::zero(1));
    }
    let inner = series_of(body, dummy, &Rat::zero(), order - 1)?;
    let mut out = Series::zero(order + 1);
    for (k, slot) in out.coeffs.iter_mut().enumerate().take(order + 1).skip(1) {
        let denom = Rat::from_i64(i64::try_from(k).ok()?);
        *slot = inner.coeff(k - 1).checked_div(&denom).ok()?;
    }
    Some(out)
}

fn flatten_mul_slice<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for item in items {
        match item {
            Expr::Mul(xs) => flatten_mul_slice(xs, out),
            other => out.push(other),
        }
    }
}

fn inv_sqrt_scale(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok();
    match expr {
        Expr::Pow(b, e) if b.as_ref() == &Expr::Symbol(var.clone()) && as_rat(e) == neg_half => {
            Some(Rat::one())
        }
        Expr::Pow(b, e) if as_rat(e) == Some(Rat::from_i64(-1)) => match b.as_ref() {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()) => {
                Some(Rat::one())
            }
            Expr::Mul(xs) => {
                let mut flat = Vec::new();
                flatten_mul_slice(xs, &mut flat);
                let (mut c, mut saw) = (Rat::one(), false);
                for x in flat {
                    if let Some(r) = as_rat(x) {
                        c = c.checked_mul(&r).ok()?;
                    } else if matches!(x, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == Expr::Symbol(var.clone()))
                        && !saw
                    {
                        saw = true;
                    } else {
                        return None;
                    }
                }
                saw.then(|| c.checked_recip().ok()).flatten()
            }
            _ => None,
        },
        _ => None,
    }
}

/// Handles `c * x^(-1/2) * ∫_0^x (f(t) * t^(-1/2)) dt = 2c * sum_{k=0}^n (a_k / (2k+1)) x^k`.
fn half_sqrt_integral_series(items: &[Expr], var: &SymbolId, order: usize) -> Option<Series> {
    let mut flat = Vec::new();
    flatten_mul_slice(items, &mut flat);
    let mut scale = Rat::one();
    let mut saw_inv_sqrt = false;
    let mut integral: Option<(&Expr, &SymbolId)> = None;
    for item in flat {
        if let Some(r) = as_rat(item) {
            scale = scale.checked_mul(&r).ok()?;
        } else if let Some(s) = (!saw_inv_sqrt).then(|| inv_sqrt_scale(item, var)).flatten() {
            scale = scale.checked_mul(&s).ok()?;
            saw_inv_sqrt = true;
        } else if let Expr::Integral {
            body,
            var: Some(t),
            bounds: Some((lo, hi)),
        } = item
            && lo.as_ref() == &Expr::int(0)
            && hi.as_ref() == &Expr::Symbol(var.clone())
            && integral.is_none()
        {
            integral = Some((body.as_ref(), t));
        } else {
            return None;
        }
    }
    let (body, t) = saw_inv_sqrt.then_some(integral).flatten()?;
    let mut b_flat = Vec::new();
    match body {
        Expr::Mul(xs) => flatten_mul_slice(xs, &mut b_flat),
        _ => return None,
    }
    let (mut b_rest, mut saw_t) = (Vec::new(), false);
    for bi in b_flat {
        if let Some(s) = (!saw_t).then(|| inv_sqrt_scale(bi, t)).flatten() {
            scale = scale.checked_mul(&s).ok()?;
            saw_t = true;
        } else {
            b_rest.push(bi.clone());
        }
    }
    if !saw_t || b_rest.is_empty() {
        return None;
    }
    let f_expr = if b_rest.len() == 1 {
        b_rest.remove(0)
    } else {
        Expr::mul(b_rest)
    };
    let f_series = series_of(&f_expr, t, &Rat::zero(), order)?;
    let two_c = scale.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut out = Series::zero(order + 1);
    for (k, slot) in out.coeffs.iter_mut().enumerate().take(order + 1) {
        let denom = Rat::from_i64(2 * i64::try_from(k).ok()? + 1);
        *slot = f_series
            .coeff(k)
            .checked_mul(&two_c)
            .and_then(|v| v.checked_div(&denom))
            .ok()?;
    }
    Some(out)
}
