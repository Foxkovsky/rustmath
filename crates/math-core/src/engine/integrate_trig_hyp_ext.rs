//! Extended trigonometric and hyperbolic substitutions & rational forms:
//! - `u = tan(x)` for `1 / (a*sin^2(x) + b*sin(x)*cos(x) + c*cos^2(x) + d)`
//! - `u = tanh(x)` for `1 / (a*sinh^2(x) + b*cosh^2(x))`
//! - `sin(2x) = 2*sin(x)*cos(x)` / `cos(2x) = cos^2(x) - sin^2(x)` rewrites
//! - `sin(x)/(1 ± sin(x))`, `(1 + cot(x))/(1 - cot(x))`, `cosh^4`, `tanh^4`, `tanh^5`,
//!   `1/(sinh*cosh)`, `1/(sinh^2*cosh^2)`, `1/(cosh - 1)`
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;

use super::integrate::{SubstTrace, basic, fresh, linear_slope, replace};
use super::integrate_kernel::drop_positive_abs;

pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr).or_else(|| canon(expr).ok().and_then(|e| as_rat(&e)))
}

pub(super) fn scaled(expr: Expr, c: &Rat) -> Expr {
    if c.is_one() {
        expr
    } else {
        Expr::mul(vec![rat_to_expr(c), expr])
    }
}

pub(super) fn flat_mul(expr: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    push_mul(expr, &mut out);
    out
}

fn push_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| push_mul(i, out)),
        Expr::Pow(base, exp)
            if let Some(p) = const_rat(exp)
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64()) =>
        {
            match base.as_ref() {
                Expr::Mul(items) => {
                    for item in items {
                        push_mul(&Expr::pow(item.clone(), Expr::int(p)), out);
                    }
                }
                Expr::Pow(inner, inner_exp)
                    if let Some(q) = const_rat(inner_exp)
                        .filter(Rat::is_integer)
                        .and_then(|r| r.numer().to_i64())
                        && let Some(prod) = p.checked_mul(q) =>
                {
                    push_mul(&Expr::pow(inner.as_ref().clone(), Expr::int(prod)), out);
                }
                _ => out.push(expr.clone()),
            }
        }
        other => out.push(other.clone()),
    }
}

pub(super) fn inv_denom(expr: &Expr) -> Option<(Rat, Expr)> {
    let (mut c, mut den) = (Rat::one(), None);
    for f in flat_mul(expr) {
        if let Some(r) = const_rat(&f) {
            c = c.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && const_rat(&e) == Some(Rat::from_i64(-1))
            && den.is_none()
        {
            den = Some(b.as_ref().clone());
        } else {
            return None;
        }
    }
    Some((c, den?))
}

/// Parses `a*f^2 + b*f*g + c*g^2 + d` where `(f, g)` is `(sin, cos)` or `(sinh, cosh)`.
fn parse_quad_pair(
    den: &Expr,
    var: &SymbolId,
    k_s: FuncKind,
    k_c: FuncKind,
) -> Option<(Rat, Rat, Rat, Rat, Expr)> {
    let terms = match den {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut a, mut b, mut c, mut d) = (Rat::zero(), Rat::zero(), Rat::zero(), Rat::zero());
    let mut shared_arg: Option<Expr> = None;
    for t in terms {
        if let Some(r) = const_rat(t) {
            d = d.checked_add(&r).ok()?;
            continue;
        }
        let (mut coef, mut ps, mut pc) = (Rat::one(), 0i64, 0i64);
        for f in flat_mul(t) {
            if let Some(r) = const_rat(&f) {
                coef = coef.checked_mul(&r).ok()?;
            } else if let Some((k, arg, p)) = func_pow(&f, k_s, k_c) {
                match &shared_arg {
                    None => shared_arg = Some(arg),
                    Some(prev) if *prev != arg => return None,
                    _ => {}
                }
                if k == k_s { ps += p } else { pc += p }
            } else {
                return None;
            }
        }
        match (ps, pc) {
            (2, 0) => a = a.checked_add(&coef).ok()?,
            (1, 1) => b = b.checked_add(&coef).ok()?,
            (0, 2) => c = c.checked_add(&coef).ok()?,
            _ => return None,
        }
    }
    let arg = shared_arg?;
    linear_slope(&arg, var)?;
    Some((a, b, c, d, arg))
}

fn func_pow(expr: &Expr, k1: FuncKind, k2: FuncKind) -> Option<(FuncKind, Expr, i64)> {
    if let Expr::Func(k, a) = expr
        && (*k == k1 || *k == k2)
        && a.len() == 1
    {
        return Some((*k, a[0].clone(), 1));
    }
    if let Expr::Pow(base, exp) = expr
        && let Expr::Func(k, a) = base.as_ref()
        && (*k == k1 || *k == k2)
        && a.len() == 1
        && let Some(p) = const_rat(exp)
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .filter(|&p| (1..=2).contains(&p))
    {
        return Some((*k, a[0].clone(), p));
    }
    None
}

fn build_quad_u_denom(u_sym: &Expr, a_eff: &Rat, b: &Rat, c_eff: &Rat) -> Option<Expr> {
    let mut den_terms = Vec::new();
    if !a_eff.is_zero() {
        den_terms.push(scaled(Expr::pow(u_sym.clone(), Expr::int(2)), a_eff));
    }
    if !b.is_zero() {
        den_terms.push(scaled(u_sym.clone(), b));
    }
    if !c_eff.is_zero() {
        den_terms.push(rat_to_expr(c_eff));
    }
    (!den_terms.is_empty()).then(|| Expr::add(den_terms))
}

/// `u = tan(arg)` for `k / (a*sin^2 + b*sin*cos + c*cos^2 + d)`
/// and `u = tanh(arg)` for `k / (a*sinh^2 + b*sinh*cosh + c*cosh^2)`.
fn try_tan_or_tanh_quad_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    let Some((scale, den)) = inv_denom(expr) else {
        return Ok(None);
    };
    let (is_hyp, a, b, c, d, arg) =
        if let Some((a, b, c, d, arg)) = parse_quad_pair(&den, var, FuncKind::Sin, FuncKind::Cos) {
            (false, a, b, c, d, arg)
        } else if let Some((a, b, c, d, arg)) =
            parse_quad_pair(&den, var, FuncKind::Sinh, FuncKind::Cosh)
            && d.is_zero()
        {
            (true, a, b, c, d, arg)
        } else {
            return Ok(None);
        };
    let Some((slope, _)) = linear_slope(&arg, var) else {
        return Ok(None);
    };
    let (Some(a_eff), Some(c_eff)) = (a.checked_add(&d).ok(), c.checked_add(&d).ok()) else {
        return Ok(None);
    };
    let u = fresh(var, &[expr]);
    let u_sym = Expr::Symbol(u.clone());
    let Some(den_u) = build_quad_u_denom(&u_sym, &a_eff, &b, &c_eff) else {
        return Ok(None);
    };
    let Ok(eff_scale) = scale.checked_div(&slope) else {
        return Ok(None);
    };
    let reduced = canon(&scaled(Expr::pow(den_u, Expr::int(-1)), &eff_scale))?;
    let Some(primitive) = basic(&reduced, &u, depth + 1)? else {
        return Ok(None);
    };
    let inner_kind = if is_hyp {
        FuncKind::Tanh
    } else {
        FuncKind::Tan
    };
    let sec_base = if is_hyp {
        FuncKind::Cosh
    } else {
        FuncKind::Cos
    };
    let inner = Expr::func(inner_kind, vec![arg.clone()]);
    let differential = canon(&scaled(
        Expr::pow(Expr::func(sec_base, vec![arg]), Expr::int(-2)),
        &slope,
    ))?;
    let back = replace(&primitive, &u_sym, &inner);
    let result = canon(&drop_positive_abs(&back, var))?;
    Ok(Some(SubstTrace {
        var: u,
        inner,
        differential,
        reduced,
        primitive,
        result,
    }))
}

/// Expands `sin(2*x)` -> `2*sin(x)*cos(x)` and `cos(2*x)` -> `cos(x)^2 - sin(x)^2` when mixed
/// with single-angle `sin(x)` or `cos(x)`.
fn expand_double_angle(expr: &Expr, var: &SymbolId, changed: &mut bool) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sin, args) if args.len() == 1 => {
            if let Some((slope, intercept)) = linear_slope(&args[0], var)
                && intercept.is_zero()
                && slope == Rat::from_i64(2)
            {
                *changed = true;
                let x = Expr::Symbol(var.clone());
                return Expr::mul(vec![
                    Expr::int(2),
                    Expr::func(FuncKind::Sin, vec![x.clone()]),
                    Expr::func(FuncKind::Cos, vec![x]),
                ]);
            }
            expr.clone()
        }
        Expr::Func(FuncKind::Cos, args) if args.len() == 1 => {
            if let Some((slope, intercept)) = linear_slope(&args[0], var)
                && intercept.is_zero()
                && slope == Rat::from_i64(2)
            {
                *changed = true;
                let x = Expr::Symbol(var.clone());
                return Expr::add(vec![
                    Expr::pow(Expr::func(FuncKind::Cos, vec![x.clone()]), Expr::int(2)),
                    Expr::mul(vec![
                        Expr::int(-1),
                        Expr::pow(Expr::func(FuncKind::Sin, vec![x]), Expr::int(2)),
                    ]),
                ]);
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| expand_double_angle(x, var, changed))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| expand_double_angle(x, var, changed))
                .collect(),
        ),
        Expr::Pow(a, b) => Expr::pow(
            expand_double_angle(a, var, changed),
            expand_double_angle(b, var, changed),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| expand_double_angle(x, var, changed))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn has_single_angle_trig(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args)
            if args.len() == 1 && matches!(&args[0], Expr::Symbol(s) if s == var) =>
        {
            true
        }
        _ => expr.any_child(|c| has_single_angle_trig(c, var)),
    }
}

/// Tries `u = cos^2(x)` / `u = cos(x)` after expanding `sin(2x)`, or `u = tan(x)` / `u = tanh(x)`.
pub(super) fn trig_hyp_subst_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    if let Some(trace) = try_tan_or_tanh_quad_trace(expr, var, depth)? {
        return Ok(Some(trace));
    }
    if has_single_angle_trig(expr, var) {
        let mut changed = false;
        let expanded = canon(&expand_double_angle(expr, var, &mut changed))?;
        if changed
            && let Some(trace) = super::integrate::substitution_trace(&expanded, var, depth + 1)?
        {
            return Ok(Some(trace));
        }
    }
    Ok(None)
}
