//! Symbolic antiderivatives expressed via core special functions
//! (`erf`, `Si`, `Ci`, `Ei`, `li`, `fresnels`, `fresnelc`).
//!
//! Every emitted primitive has an exact symbolic derivative checked by the TCB
//! verifier (`Confidence::Proved`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

/// Attempts to integrate a single term (possibly with constant factors) into a
/// core special function.
pub(crate) fn special_antiderivative(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Mul(items) = expr {
        let mut consts = Vec::new();
        let mut rest = Vec::new();
        for item in items {
            if item.free_symbols().contains(var) {
                rest.push(item.clone());
            } else {
                consts.push(item.clone());
            }
        }
        if !consts.is_empty() && !rest.is_empty() {
            let core = if rest.len() == 1 {
                rest.remove(0)
            } else {
                Expr::mul(rest)
            };
            if let Some(prim) = special_core(&core, var)? {
                consts.push(prim);
                return Ok(Some(canon(&Expr::mul(consts))?));
            }
            return Ok(None);
        }
    }
    special_core(expr, var)
}

fn special_core(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(prim) = gaussian_erf(expr, var)? {
        return Ok(Some(prim));
    }
    if let Some(prim) = fresnel_trig(expr, var)? {
        return Ok(Some(prim));
    }
    if let Some(prim) = div_by_x_special(expr, var)? {
        return Ok(Some(prim));
    }
    if let Some(prim) = log_integral(expr, var)? {
        return Ok(Some(prim));
    }
    Ok(None)
}

/// `e^(-a * x^2)` (`a > 0`) or `e^(-(a*x + b)^2)` -> `erf(...)`.
fn gaussian_erf(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Pow(base, exp) = expr else {
        return Ok(None);
    };
    if *base.as_ref() != Expr::Const(MathConst::E) {
        return Ok(None);
    }
    let Ok(Some(poly)) = UniPoly::from_expr(exp, var) else {
        return Ok(None);
    };
    if poly.degree() != Some(2) {
        return Ok(None);
    }
    let a2 = poly.coeff(2);
    let a1 = poly.coeff(1);
    let a0 = poly.coeff(0);
    if !a2.is_negative() {
        return Ok(None);
    }
    let pos_a = a2.neg_val();
    // Require exact completed square `-pos_a * (x + shift)^2`: `a1^2 == 4 * a2 * a0`.
    let disc = a1
        .checked_mul(&a1)
        .and_then(|s| {
            a2.checked_mul(&a0)
                .and_then(|p| p.checked_mul(&Rat::from_i64(4)))
                .and_then(|q| s.checked_sub(&q))
        })
        .ok();
    if disc.is_none_or(|d| !d.is_zero()) {
        return Ok(None);
    }
    let sqrt_a = if pos_a.is_one() {
        Expr::int(1)
    } else {
        Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&pos_a)])
    };
    let x = Expr::Symbol(var.clone());
    let arg = if a1.is_zero() {
        canon(&Expr::mul(vec![sqrt_a.clone(), x]))?
    } else {
        let two_a = pos_a
            .checked_mul(&Rat::from_i64(2))
            .map_err(crate::canon::eval::to_unsupported)?;
        let shift = a1
            .neg_val()
            .checked_div(&two_a)
            .map_err(crate::canon::eval::to_unsupported)?;
        let shifted = Expr::add(vec![x, rat_to_expr(&shift)]);
        canon(&Expr::mul(vec![sqrt_a.clone(), shifted]))?
    };
    let coeff = Expr::mul(vec![
        Expr::func(FuncKind::Sqrt, vec![Expr::Const(MathConst::Pi)]),
        Expr::pow(Expr::mul(vec![Expr::int(2), sqrt_a]), Expr::int(-1)),
    ]);
    let prim = Expr::mul(vec![coeff, Expr::func(FuncKind::Erf, vec![arg])]);
    Ok(Some(canon(&prim)?))
}

/// `sin(a * x^2)` / `cos(a * x^2)` (`a > 0`) -> Fresnel `S` / `C`.
fn fresnel_trig(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = expr else {
        return Ok(None);
    };
    let [arg] = args.as_slice() else {
        return Ok(None);
    };
    let Ok(Some(poly)) = UniPoly::from_expr(arg, var) else {
        return Ok(None);
    };
    if poly.degree() != Some(2) || !poly.coeff(1).is_zero() || !poly.coeff(0).is_zero() {
        return Ok(None);
    }
    let a = poly.coeff(2);
    if !a.is_positive() {
        return Ok(None);
    }
    let two_a = a
        .checked_mul(&Rat::from_i64(2))
        .map_err(crate::canon::eval::to_unsupported)?;
    let s_two_a = Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&two_a)]);
    let s_pi = Expr::func(FuncKind::Sqrt, vec![Expr::Const(MathConst::Pi)]);
    let scale = Expr::mul(vec![
        s_two_a.clone(),
        Expr::pow(s_pi.clone(), Expr::int(-1)),
    ]);
    let inv_scale = Expr::mul(vec![s_pi, Expr::pow(s_two_a, Expr::int(-1))]);
    let fresnel_kind = if *kind == FuncKind::Sin {
        FuncKind::FresnelS
    } else {
        FuncKind::FresnelC
    };
    let prim = Expr::mul(vec![
        inv_scale,
        Expr::func(
            fresnel_kind,
            vec![Expr::mul(vec![scale, Expr::Symbol(var.clone())])],
        ),
    ]);
    Ok(Some(canon(&prim)?))
}

/// `sin(a*x)/x -> Si(a*x)`, `cos(a*x)/x -> Ci(a*x)`, `e^(a*x)/x -> Ei(a*x)`.
fn div_by_x_special(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(xs) = expr else {
        return Ok(None);
    };
    if xs.len() != 2 {
        return Ok(None);
    }
    let x = Expr::Symbol(var.clone());
    let is_inv_x = |e: &Expr| matches!(e, Expr::Pow(b, p) if b.as_ref() == &x && as_rat(p) == Some(Rat::from_i64(-1)));
    let idx = if is_inv_x(&xs[0]) {
        0
    } else if is_inv_x(&xs[1]) {
        1
    } else {
        return Ok(None);
    };
    let other = &xs[1 - idx];
    let linear_zero_const = |arg: &Expr| -> bool {
        UniPoly::from_expr(arg, var)
            .ok()
            .flatten()
            .is_some_and(|p| p.degree() == Some(1) && p.coeff(0).is_zero())
    };
    let prim = match other {
        Expr::Func(FuncKind::Sin, a) if a.len() == 1 && linear_zero_const(&a[0]) => {
            Expr::func(FuncKind::Si, vec![a[0].clone()])
        }
        Expr::Func(FuncKind::Cos, a) if a.len() == 1 && linear_zero_const(&a[0]) => {
            Expr::func(FuncKind::Ci, vec![a[0].clone()])
        }
        Expr::Pow(b, e) if *b.as_ref() == Expr::Const(MathConst::E) && linear_zero_const(e) => {
            Expr::func(FuncKind::Ei, vec![e.as_ref().clone()])
        }
        _ => return Ok(None),
    };
    Ok(Some(canon(&prim)?))
}

/// `1 / ln(x) -> li(x)` and `x^k / ln(x) -> li(x^(k+1))` (`k != -1`).
fn log_integral(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let is_inv_ln = |e: &Expr| {
        matches!(
            e,
            Expr::Pow(b, p)
                if as_rat(p) == Some(Rat::from_i64(-1))
                    && matches!(b.as_ref(), Expr::Func(FuncKind::Ln, a) if a.as_slice() == [x.clone()])
        )
    };
    if is_inv_ln(expr) {
        return Ok(Some(Expr::func(FuncKind::Li, vec![x])));
    }
    let Expr::Mul(xs) = expr else {
        return Ok(None);
    };
    if xs.len() != 2 {
        return Ok(None);
    }
    let idx = if is_inv_ln(&xs[0]) {
        0
    } else if is_inv_ln(&xs[1]) {
        1
    } else {
        return Ok(None);
    };
    let k = match &xs[1 - idx] {
        e if e == &x => Rat::one(),
        Expr::Pow(b, p) if b.as_ref() == &x => match as_rat(p) {
            Some(r) if r != Rat::from_i64(-1) => r,
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let next = k
        .checked_add(&Rat::one())
        .map_err(crate::canon::eval::to_unsupported)?;
    let arg = canon(&Expr::pow(x, rat_to_expr(&next)))?;
    Ok(Some(Expr::func(FuncKind::Li, vec![arg])))
}
