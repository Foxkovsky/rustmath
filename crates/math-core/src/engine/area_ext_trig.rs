//! Trigonometric interior-zero isolation for `area_ext`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, Rat};

use super::super::area::{approximate, strictly_inside, trig_zeros};
use super::flatten_mul;

pub(super) fn trig_combo_interior_roots(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    if let Some(roots) = sin_cos_product_zeros(body, var, lower, upper) {
        return Some(roots);
    }
    cos_sin_sum_zeros(body, var, lower, upper)
}

fn sin_cos_product_zeros(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let (mut has_sin, mut has_cos) = (false, false);
    let mut arg: Option<&Expr> = None;
    for f in factors {
        if !f.free_symbols().contains(var) {
            continue;
        }
        let (base, exp_pos) = match f {
            Expr::Pow(b, e) => (b.as_ref(), as_rat(e).is_some_and(|r| r.is_positive())),
            other => (other, true),
        };
        if !exp_pos {
            return None;
        }
        match base {
            Expr::Func(FuncKind::Sin, a) if a.len() == 1 => {
                if arg.is_some_and(|prev| prev != &a[0]) {
                    return None;
                }
                arg = Some(&a[0]);
                has_sin = true;
            }
            Expr::Func(FuncKind::Cos, a) if a.len() == 1 => {
                if arg.is_some_and(|prev| prev != &a[0]) {
                    return None;
                }
                arg = Some(&a[0]);
                has_cos = true;
            }
            _ => return None,
        }
    }
    let u = arg?;
    let mut roots = Vec::new();
    if has_sin {
        roots.extend(trig_zeros(FuncKind::Sin, u, var, lower, upper)?);
    }
    if has_cos {
        roots.extend(trig_zeros(FuncKind::Cos, u, var, lower, upper)?);
    }
    roots.sort_by(|l, r| {
        approximate(l)
            .partial_cmp(&approximate(r))
            .unwrap_or(Ordering::Equal)
    });
    roots.dedup();
    Some(roots)
}

fn cos_sin_sum_zeros(body: &Expr, var: &SymbolId, lower: &Expr, upper: &Expr) -> Option<Vec<Expr>> {
    let Expr::Add(terms) = body else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let (mut c_sin, mut c_cos) = (None::<Rat>, None::<Rat>);
    let mut arg: Option<Expr> = None;
    for term in terms {
        let (coeff, kind, u) = extract_trig_term(term)?;
        if arg.as_ref().is_some_and(|prev| prev != &u) {
            return None;
        }
        arg = Some(u);
        match kind {
            FuncKind::Sin if c_sin.is_none() => c_sin = Some(coeff),
            FuncKind::Cos if c_cos.is_none() => c_cos = Some(coeff),
            _ => return None,
        }
    }
    let (cs, cc, u) = (c_sin?, c_cos?, arg?);
    let (slope, intercept) = super::super::integrate::linear_slope(&u, var)?;
    if !intercept.is_zero() || slope.is_zero() || (cs != cc && cs != cc.neg_val()) {
        return None;
    }
    let offset = if cs == cc {
        Rat::new(Int::from_i64(3), Int::from_i64(4)).ok()?
    } else {
        Rat::new(Int::from_i64(1), Int::from_i64(4)).ok()?
    };
    let (a, b) = (approximate(lower)?, approximate(upper)?);
    let scale =
        slope.numer().to_i64()? as f64 / (slope.denom().to_i64()? as f64 * std::f64::consts::PI);
    let (s0, s1) = ((a * scale).min(b * scale), (a * scale).max(b * scale));
    let (start, end) = ((s0.floor() as i64) - 2, (s1.ceil() as i64) + 2);
    if end - start > 512 {
        return None;
    }
    let mut roots = Vec::new();
    for n in start..=end {
        let coeff = Rat::from_i64(n)
            .checked_add(&offset)
            .ok()?
            .checked_div(&slope)
            .ok()?;
        let root = canon(&Expr::mul(vec![
            rat_to_expr(&coeff),
            Expr::constant(MathConst::Pi),
        ]))
        .ok()?;
        if strictly_inside(&root, lower, upper) {
            roots.push(root);
        }
    }
    roots.sort_by(|l, r| {
        approximate(l)
            .partial_cmp(&approximate(r))
            .unwrap_or(Ordering::Equal)
    });
    Some(roots)
}

fn extract_trig_term(expr: &Expr) -> Option<(Rat, FuncKind, Expr)> {
    match expr {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) if a.len() == 1 => {
            Some((Rat::one(), *k, a[0].clone()))
        }
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut trig = None;
            for x in xs {
                if let Some(r) = as_rat(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = x
                    && a.len() == 1
                    && trig.is_none()
                {
                    trig = Some((*k, a[0].clone()));
                } else {
                    return None;
                }
            }
            let (k, u) = trig?;
            Some((coeff, k, u))
        }
        _ => None,
    }
}
