//! Extended interior-zero isolation and nonnegative improper area support.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, Obligation, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::area::{approximate, polynomial_roots, strictly_inside};
use super::kernels::KernelOutcome;

#[path = "area_ext_trig.rs"]
mod trig;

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
    if let Some(roots) = ln_interior_roots(body, var, lower, upper) {
        return Some(roots);
    }
    if let Some(roots) = trig::trig_combo_interior_roots(body, var, lower, upper) {
        return Some(roots);
    }
    if let Some(roots) = rational_interior_roots(body, var, lower, upper) {
        return Some(roots);
    }
    if let Some(roots) = root_poly_interior_roots(body, var, lower, upper) {
        return Some(roots);
    }
    strictly_positive_radical(body, var, lower, upper)
}

/// Evaluates an improper area integral when the integrand is provably nonnegative on `(lower, upper)`.
pub(super) fn improper_area(
    current: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !nonneg_on_improper(body, var, lower, upper) {
        return Ok(None);
    }
    let Some(mut out) = super::definite::improper_step(current, Some(var))? else {
        return Ok(None);
    };
    if let Some((_, last)) = out.extra_steps.last_mut() {
        last.obligation = Obligation::AreaCheck;
    } else {
        out.step.obligation = Obligation::AreaCheck;
    }
    Ok(Some(out))
}

fn nonneg_on_improper(body: &Expr, var: &SymbolId, lower: &Expr, upper: &Expr) -> bool {
    let (Some(a), Some(b)) = (approximate(lower), approximate(upper)) else {
        return false;
    };
    if a >= b {
        return false;
    }
    if is_sign_constant_exp(body, var) {
        return true;
    }
    if let Ok(Some(form)) = extract_rational(body, var) {
        let Some(n_roots) = polynomial_roots(&form.numer) else {
            return false;
        };
        let Some(d_roots) = polynomial_roots(&form.denom) else {
            return false;
        };
        let has_interior = n_roots
            .iter()
            .chain(d_roots.iter())
            .filter_map(|r| approximate(&r.to_expr()))
            .any(|x| x > a + 1e-9 && x < b - 1e-9);
        if !has_interior {
            let probe = if b.is_finite() {
                0.5 * (a + b)
            } else {
                a + 1.0
            };
            let pt = Expr::rat((probe * 100.0).round() as i64, 100);
            if let Ok(val) = canon(&super::limits_helpers::substitute(body, var, &pt)) {
                return approximate(&val).is_some_and(|v| v > 0.0);
            }
        }
    }
    if let Some(roots) = strictly_positive_radical(body, var, lower, upper) {
        return roots.is_empty();
    }
    // e.g. x / sqrt(1 - x^2) on [0, 1]
    if a >= 0.0
        && b.is_finite()
        && let Expr::Mul(xs) = body
        && xs.len() == 2
        && xs.iter().any(|x| x == &Expr::Symbol(var.clone()))
        && xs.iter().any(|x| is_inv_sqrt_pos(x, var, a, b))
    {
        return true;
    }
    false
}

fn is_inv_sqrt_pos(expr: &Expr, var: &SymbolId, a: f64, b: f64) -> bool {
    let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok();
    let rad = match expr {
        Expr::Pow(base, exp) if as_rat(exp) == neg_half => base.as_ref(),
        Expr::Pow(base, exp) if as_rat(exp) == Some(Rat::from_i64(-1)) => {
            if let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
                && args.len() == 1
            {
                &args[0]
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let Ok(Some(poly)) = UniPoly::from_expr(rad, var) else {
        return false;
    };
    let Some(roots) = polynomial_roots(&poly) else {
        return false;
    };
    let no_interior = !roots
        .iter()
        .filter_map(|r| approximate(&r.to_expr()))
        .any(|x| x > a + 1e-9 && x < b - 1e-9);
    let mid = 0.5 * (a + b);
    let pt = Expr::rat((mid * 1000.0).round() as i64, 1000);
    no_interior
        && canon(&super::limits_helpers::substitute(rad, var, &pt))
            .ok()
            .and_then(|v| approximate(&v))
            .is_some_and(|v| v > 0.0)
}

fn ln_interior_roots(body: &Expr, var: &SymbolId, lower: &Expr, upper: &Expr) -> Option<Vec<Expr>> {
    let (a, b) = (approximate(lower)?, approximate(upper)?);
    if a.min(b) <= 0.0 {
        return None;
    }
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut saw_ln = false;
    for f in factors {
        if !f.free_symbols().contains(var) {
            continue;
        }
        if matches!(f, Expr::Func(FuncKind::Ln, args) if args.len() == 1 && args[0] == Expr::Symbol(var.clone()))
        {
            saw_ln = true;
        } else if matches!(f, Expr::Pow(base, exp) if base.as_ref() == &Expr::Symbol(var.clone()) && as_rat(exp).is_some())
            || f == &Expr::Symbol(var.clone())
        {
            continue;
        } else {
            return None;
        }
    }
    if !saw_ln {
        return None;
    }
    let one = Expr::int(1);
    Some(if strictly_inside(&one, lower, upper) {
        vec![one]
    } else {
        Vec::new()
    })
}

fn strictly_positive_radical(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    let (a, b) = (approximate(lower)?, approximate(upper)?);
    let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
    if !lo.is_finite() || !hi.is_finite() {
        return None;
    }
    let mut factors = Vec::new();
    if let Expr::Pow(base, exp) = body
        && as_rat(exp) == Some(Rat::from_i64(-1))
        && let Expr::Mul(xs) = base.as_ref()
    {
        for x in xs {
            factors.push(Expr::pow(x.clone(), Expr::int(-1)));
        }
    } else {
        let mut refs = Vec::new();
        flatten_mul(body, &mut refs);
        factors.extend(refs.into_iter().cloned());
    }
    let mut saw_rad = false;
    for f in &factors {
        if !f.free_symbols().contains(var) {
            continue;
        }
        if is_inv_sqrt_pos(f, var, lo, hi) {
            saw_rad = true;
        } else if let Expr::Pow(base, exp) = f
            && base.as_ref() == &Expr::Symbol(var.clone())
            && as_rat(exp) == Some(Rat::from_i64(-1))
            && (lo > 0.0 || hi < 0.0)
        {
            continue;
        } else {
            return None;
        }
    }
    saw_rad.then(Vec::new)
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

fn root_poly_interior_roots(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<Vec<Expr>> {
    let (lo, _) = ordered_bounds(lower, upper)?;
    if lo.sign_real().ok()? == Ordering::Less {
        return None;
    }
    let t_var = SymbolId::new("__area_root_t");
    for deg in [2u32, 3u32] {
        let Some(substituted) = substitute_root_var(body, var, &t_var, deg) else {
            continue;
        };
        let Some(poly) = UniPoly::from_expr(&substituted, &t_var).ok().flatten() else {
            continue;
        };
        if poly.is_zero() {
            continue;
        }
        let Some(t_roots) = polynomial_roots(&poly) else {
            continue;
        };
        let mut x_roots = Vec::new();
        for tr in t_roots {
            if tr.sign_real().ok()? == Ordering::Greater {
                let mut pw = tr.clone();
                for _ in 1..deg {
                    pw = pw.checked_mul(&tr).ok()?;
                }
                let expr = pw.to_expr();
                if strictly_inside(&expr, lower, upper) && !x_roots.contains(&expr) {
                    x_roots.push(expr);
                }
            }
        }
        return Some(x_roots);
    }
    None
}

fn substitute_root_var(expr: &Expr, var: &SymbolId, t_var: &SymbolId, deg: u32) -> Option<Expr> {
    if !expr.free_symbols().contains(var) {
        return Some(expr.clone());
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(Expr::pow(
            Expr::Symbol(t_var.clone()),
            Expr::int(i64::from(deg)),
        )),
        Expr::Func(FuncKind::Sqrt, args)
            if deg == 2 && args.len() == 1 && matches!(&args[0], Expr::Symbol(s) if s == var) =>
        {
            Some(Expr::Symbol(t_var.clone()))
        }
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && as_rat(&args[0]) == Some(Rat::from_i64(i64::from(deg)))
                && matches!(&args[1], Expr::Symbol(s) if s == var) =>
        {
            Some(Expr::Symbol(t_var.clone()))
        }
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            let r = as_rat(e)?;
            let scaled = r.checked_mul(&Rat::from_i64(i64::from(deg))).ok()?;
            if !scaled.is_integer() || scaled.is_negative() {
                return None;
            }
            Some(Expr::pow(
                Expr::Symbol(t_var.clone()),
                Expr::Int(scaled.numer()),
            ))
        }
        Expr::Add(items) => Some(Expr::add(
            items
                .iter()
                .map(|i| substitute_root_var(i, var, t_var, deg))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items
                .iter()
                .map(|i| substitute_root_var(i, var, t_var, deg))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(var) => Some(Expr::pow(
            substitute_root_var(b, var, t_var, deg)?,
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
