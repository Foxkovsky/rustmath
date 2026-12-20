//! Extended interior-zero isolation for geometric area integrals:
//! rational functions without poles on `[a, b]`, sign-constant exponentials,
//! and polynomials in `sqrt(x)` on `[a, b] >= 0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::area::{polynomial_roots, strictly_inside};

/// Isolates all interior zeros of `body` on `(lower, upper)` for extended shapes.
pub(super) fn extended_zero_roots(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    if is_sign_constant_exp(body, var) {
        return Some(Vec::new());
    }
    if let Some(roots) = rational_interior_roots(body, var, lower, upper) {
        return Some(roots);
    }
    sqrt_poly_interior_roots(body, var, lower, upper)
}

fn is_sign_constant_exp(expr: &Expr, var: &SymbolId) -> bool {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut saw_exp = false;
    for f in factors {
        if !f.free_symbols().contains(var) {
            if let Ok(Some(s)) = QuadSurd::try_from_expr(&canon(f).unwrap_or_else(|_| f.clone()))
                && s.is_zero()
            {
                return false;
            }
            continue;
        }
        if let Expr::Pow(b, e) = f
            && (matches!(b.as_ref(), Expr::Const(MathConst::E))
                || as_rat(b).is_some_and(|r| r.is_positive()))
            && UniPoly::from_expr(e, var).ok().flatten().is_some()
        {
            saw_exp = true;
        } else {
            return false;
        }
    }
    saw_exp
}

fn rational_interior_roots(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    let form = extract_rational(body, var).ok()??;
    if form.denom.degree().is_none_or(|d| d == 0) {
        return None;
    }
    let (lo, hi) = ordered_bounds(lower, upper)?;
    let denom_roots = polynomial_roots(&form.denom)?;
    if denom_roots.iter().any(|r| !is_outside_closed(r, &lo, &hi)) {
        return None;
    }
    let numer_roots = polynomial_roots(&form.numer)?;
    Some(
        numer_roots
            .into_iter()
            .map(|r| r.to_expr())
            .filter(|r| strictly_inside(r, lower, upper))
            .collect(),
    )
}

fn sqrt_poly_interior_roots(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    let (lo, hi) = ordered_bounds(lower, upper)?;
    if lo.sign_real().ok()? == Ordering::Less {
        return None;
    }
    let t_var = SymbolId::new("__area_sqrt_t");
    let substituted = substitute_sqrt_var(body, var, &t_var)?;
    let poly = UniPoly::from_expr(&substituted, &t_var).ok()??;
    if poly.is_zero() {
        return None;
    }
    let t_roots = polynomial_roots(&poly)?;
    let mut x_roots = Vec::new();
    for tr in t_roots {
        if tr.sign_real().ok()? == Ordering::Greater {
            let sq = tr.checked_mul(&tr).ok()?;
            let expr = sq.to_expr();
            if strictly_inside(&expr, lower, upper) && !x_roots.contains(&expr) {
                x_roots.push(expr);
            }
        }
    }
    let _ = hi;
    Some(x_roots)
}

fn substitute_sqrt_var(expr: &Expr, var: &SymbolId, t_var: &SymbolId) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(Expr::pow(Expr::Symbol(t_var.clone()), Expr::int(2))),
        Expr::Func(FuncKind::Sqrt, args)
            if args.len() == 1 && matches!(&args[0], Expr::Symbol(s) if s == var) =>
        {
            Some(Expr::Symbol(t_var.clone()))
        }
        Expr::Add(items) => Some(Expr::add(
            items
                .iter()
                .map(|i| substitute_sqrt_var(i, var, t_var))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items
                .iter()
                .map(|i| substitute_sqrt_var(i, var, t_var))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(var) => Some(Expr::pow(
            substitute_sqrt_var(b, var, t_var)?,
            e.as_ref().clone(),
        )),
        _ => None,
    }
}

fn ordered_bounds(lower: &Expr, upper: &Expr) -> Option<(QuadSurd, QuadSurd)> {
    let a = QuadSurd::try_from_expr(&canon(lower).ok()?).ok()??;
    let b = QuadSurd::try_from_expr(&canon(upper).ok()?).ok()??;
    if a.cmp_real(&b).ok()? == Ordering::Greater {
        Some((b, a))
    } else {
        Some((a, b))
    }
}

fn is_outside_closed(pt: &QuadSurd, lo: &QuadSurd, hi: &QuadSurd) -> bool {
    pt.cmp_real(lo).ok() == Some(Ordering::Less) || pt.cmp_real(hi).ok() == Some(Ordering::Greater)
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul(i, out)),
        other => out.push(other),
    }
}
