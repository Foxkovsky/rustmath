//! Extended exact-area helpers: logarithmic integrands and nonnegative improper areas.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::{
    IntegralParts, complete_poly_roots, domain_check, eval, flatten_mul, is_sign_constant_exp,
    trig_equiv,
};

pub(super) fn exact_ln_area(parts: &IntegralParts, f: &Expr, claimed: &Expr) -> Option<bool> {
    let mut factors = Vec::new();
    flatten_mul(&parts.body, &mut factors);
    let mut saw_ln = false;
    for fac in factors {
        if !fac.free_symbols().contains(&parts.var) {
            continue;
        }
        if matches!(fac, Expr::Func(FuncKind::Ln, a) if a.len() == 1 && a[0] == Expr::Symbol(parts.var.clone()))
        {
            saw_ln = true;
        } else if matches!(fac, Expr::Pow(b, e) if b.as_ref() == &Expr::Symbol(parts.var.clone()) && super::super::exact_eval::constant_rational(e).is_some())
            || fac == &Expr::Symbol(parts.var.clone())
        {
            continue;
        } else {
            return None;
        }
    }
    if !saw_ln {
        return None;
    }
    let (a, b) = (
        super::super::numeric_eval::numeric_value(&parts.lower)?,
        super::super::numeric_eval::numeric_value(&parts.upper)?,
    );
    let (lo_e, hi_e, lo_v) = if a <= b {
        (&parts.lower, &parts.upper, a)
    } else {
        (&parts.upper, &parts.lower, b)
    };
    if lo_v < 1.0 - 1e-12 {
        return None;
    }
    let f_hi = domain_check::substitute_expr(f, &parts.var, hi_e);
    let f_lo = domain_check::substitute_expr(f, &parts.var, lo_e);
    let diff = Expr::add(vec![f_hi, Expr::mul(vec![Expr::int(-1), f_lo])]);
    Some(
        eval::eval_diff_is_zero(&diff, claimed)
            || trig_equiv::equivalent(&diff, claimed)
            || super::super::log_normal::identity_under(
                &diff,
                claimed,
                &crate::ast::Domain::real(),
            ),
    )
}

pub(crate) fn affine_radical_area(
    parts: &IntegralParts,
    claimed: &Expr,
    step: &crate::ast::Step,
    ftc_finite: impl Fn(&Expr, &IntegralParts, &Expr) -> bool,
) -> Option<bool> {
    let p = crate::poly::unipoly::affine_radical(&parts.body, &parts.var)?;
    let (a, b) = (
        super::super::exact_eval::constant_rational(&parts.lower)?,
        super::super::exact_eval::constant_rational(&parts.upper)?,
    );
    if !p.eval_rat(&a).ok()?.is_positive() || !p.eval_rat(&b).ok()?.is_positive() {
        return Some(false);
    }
    let (f, crate::ast::Confidence::Proved) = super::primitive(parts, step)? else {
        return Some(false);
    };
    let signed = if a > b {
        Expr::mul(vec![Expr::int(-1), claimed.clone()])
    } else {
        claimed.clone()
    };
    Some(ftc_finite(&f, parts, &signed))
}

pub(crate) fn area_bound(expr: &Expr) -> Option<f64> {
    if expr.is_pos_infinity() {
        Some(f64::INFINITY)
    } else if expr.is_neg_infinity() {
        Some(f64::NEG_INFINITY)
    } else {
        super::super::numeric_eval::numeric_value(expr)
    }
}

/// True when `body` is provably nonnegative on `(a, b)` for improper area verification.
pub(crate) fn improper_nonneg(parts: &IntegralParts, a: f64, b: f64) -> bool {
    if a >= b {
        return false;
    }
    if is_sign_constant_exp(&parts.body, &parts.var) {
        return true;
    }
    if let Some((numer, denom)) =
        super::super::rational_eval::univariate_fraction(&parts.body, &Expr::int(0), &parts.var)
        && let (Some(nr), Some(dr)) = (complete_poly_roots(&numer), complete_poly_roots(&denom))
        && !nr
            .iter()
            .chain(dr.iter())
            .filter_map(|r| super::super::numeric_eval::numeric_value(&r.to_expr()))
            .any(|x| x > a + 1e-9 && x < b - 1e-9)
    {
        let probe = if b.is_finite() {
            0.5 * (a + b)
        } else {
            a + 1.0
        };
        return super::super::numeric_eval::eval_at(&parts.body, &parts.var, probe)
            .is_some_and(|v| v > 0.0);
    }
    if a >= 0.0
        && b.is_finite()
        && let Expr::Mul(xs) = &parts.body
        && xs.len() == 2
        && xs.iter().any(|x| x == &Expr::Symbol(parts.var.clone()))
    {
        let other = xs.iter().find(|x| *x != &Expr::Symbol(parts.var.clone()));
        let neg_half = Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok();
        let rad = match other {
            Some(Expr::Pow(r, e)) if super::super::exact_eval::constant_rational(e) == neg_half => {
                Some(r.as_ref())
            }
            Some(Expr::Pow(b, e))
                if super::super::exact_eval::constant_rational(e) == Some(Rat::from_i64(-1)) =>
            {
                match b.as_ref() {
                    Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(rad) = rad
            && let Ok(Some(poly)) = UniPoly::from_expr(rad, &parts.var)
            && let Some(roots) = complete_poly_roots(&poly)
        {
            let no_interior = !roots
                .iter()
                .filter_map(|r| super::super::numeric_eval::numeric_value(&r.to_expr()))
                .any(|x| x > a + 1e-9 && x < b - 1e-9);
            return no_interior
                && super::super::numeric_eval::eval_at(rad, &parts.var, 0.5 * (a + b))
                    .is_some_and(|v| v > 0.0);
        }
    }
    false
}

pub(super) fn sub_root_var(
    expr: &Expr,
    var: &SymbolId,
    t_var: &SymbolId,
    deg: u32,
) -> Option<Expr> {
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
                && super::super::exact_eval::constant_rational(&args[0])
                    == Some(Rat::from_i64(i64::from(deg)))
                && matches!(&args[1], Expr::Symbol(s) if s == var) =>
        {
            Some(Expr::Symbol(t_var.clone()))
        }
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            let r = super::super::exact_eval::constant_rational(e)?;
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
                .map(|i| sub_root_var(i, var, t_var, deg))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items
                .iter()
                .map(|i| sub_root_var(i, var, t_var, deg))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(b, e) if !e.free_symbols().contains(var) => Some(Expr::pow(
            sub_root_var(b, var, t_var, deg)?,
            e.as_ref().clone(),
        )),
        _ => None,
    }
}
