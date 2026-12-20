//! Exponential and exponential-radical substitution traces:
//! - `u = b^x` (`b = e` or positive rational `b != 1`) for rational/radical functions of `b^x`.
//! - `u = sqrt(c + d*e^x)` for `R(e^x, sqrt(c + d*e^x))`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, Rat};

use super::integrate::{SubstTrace, basic, fresh};
use super::integrate_kernel::drop_positive_abs;

fn base_exp_term(expr: &Expr, var: &SymbolId) -> Option<(Expr, Rat)> {
    let Expr::Pow(base, exp) = expr else {
        return None;
    };
    if base.free_symbols().contains(var) {
        return None;
    }
    let valid = matches!(base.as_ref(), Expr::Const(MathConst::E))
        || as_rat(base).is_some_and(|r| r.is_positive() && !r.is_one());
    if !valid {
        return None;
    }
    let (slope, intercept) = super::integrate::linear_slope(exp, var)?;
    if !intercept.is_zero() || !slope.is_integer() {
        return None;
    }
    let k = slope.numer().to_i64()?;
    (k != 0 && k.unsigned_abs() <= 6).then_some((base.as_ref().clone(), slope))
}

fn find_exp_base(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Some((base, _)) = base_exp_term(expr, var) {
        return Some(base);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_exp_base(x, var))
        }
        Expr::Pow(a, b) => find_exp_base(a, var).or_else(|| find_exp_base(b, var)),
        _ => None,
    }
}

fn replace_base_exp(expr: &Expr, var: &SymbolId, target_base: &Expr, u: &Expr) -> Option<Expr> {
    if let Some((base, slope)) = base_exp_term(expr, var) {
        if base != *target_base {
            return None;
        }
        let k = slope.numer().to_i64()?;
        return Some(if k == 1 {
            u.clone()
        } else {
            Expr::pow(u.clone(), Expr::int(k))
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| replace_base_exp(x, var, target_base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| replace_base_exp(x, var, target_base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            replace_base_exp(a, var, target_base, u)?,
            replace_base_exp(b, var, target_base, u)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_base_exp(x, var, target_base, u))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(expr.clone()),
    }
}

fn has_compound_context(expr: &Expr) -> bool {
    matches!(expr, Expr::Add(_) | Expr::Func(_, _)) || expr.any_child(has_compound_context)
}

fn try_exp_base_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    if !has_compound_context(expr) {
        return Ok(None);
    }
    let Some(base) = find_exp_base(expr, var) else {
        return Ok(None);
    };
    let u = fresh(var, &[expr]);
    let u_sym = Expr::Symbol(u.clone());
    let Some(body_u) = replace_base_exp(expr, var, &base, &u_sym) else {
        return Ok(None);
    };
    let rational_u = canon(&Expr::mul(vec![
        body_u,
        Expr::pow(u_sym.clone(), Expr::int(-1)),
    ]))?;
    if rational_u.free_symbols().contains(var) {
        return Ok(None);
    }
    let raw_primitive = match basic(&rational_u, &u, depth + 1)? {
        Some(p) => p,
        None => {
            let expanded = crate::canon::canon_expand(&rational_u)?;
            let Some(p) = basic(&expanded, &u, depth + 1)? else {
                return Ok(None);
            };
            p
        }
    };
    let inner = Expr::pow(base.clone(), Expr::Symbol(var.clone()));
    let (differential, reduced, primitive) = if matches!(base, Expr::Const(MathConst::E)) {
        (inner.clone(), rational_u, raw_primitive)
    } else {
        let ln_b = Expr::ln(base);
        let inv_ln_b = Expr::pow(ln_b.clone(), Expr::int(-1));
        (
            Expr::mul(vec![ln_b, inner.clone()]),
            canon(&Expr::mul(vec![inv_ln_b.clone(), rational_u]))?,
            canon(&Expr::mul(vec![inv_ln_b, raw_primitive]))?,
        )
    };
    let back = super::integrate::replace(&primitive, &u_sym, &inner);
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

/// Finds `sqrt(c + d * e^x)` with rational `c != 0, d != 0`.
fn find_sqrt_affine_exp(expr: &Expr, var: &SymbolId) -> Option<(Expr, Rat, Rat)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [rad] = args.as_slice()
        && let Some((c, d)) = parse_affine_exp(rad, var)
    {
        return Some((expr.clone(), c, d));
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_sqrt_affine_exp(x, var))
        }
        Expr::Pow(a, b) => find_sqrt_affine_exp(a, var).or_else(|| find_sqrt_affine_exp(b, var)),
        _ => None,
    }
}

fn parse_affine_exp(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let Expr::Add(terms) = expr else {
        return None;
    };
    let (mut c, mut d) = (Rat::zero(), Rat::zero());
    for t in terms {
        if let Some(r) = as_rat(t) {
            c = c.checked_add(&r).ok()?;
        } else {
            let coeff = linear_e_x_coeff(t, var)?;
            d = d.checked_add(&coeff).ok()?;
        }
    }
    (!c.is_zero() && !d.is_zero()).then_some((c, d))
}

fn linear_e_x_coeff(term: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Some((Expr::Const(MathConst::E), slope)) = base_exp_term(term, var)
        && slope.is_one()
    {
        return Some(Rat::one());
    }
    let Expr::Mul(xs) = term else { return None };
    let (mut coeff, mut found) = (Rat::one(), false);
    for x in xs {
        if let Some(r) = as_rat(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if !found
            && let Some((Expr::Const(MathConst::E), slope)) = base_exp_term(x, var)
            && slope.is_one()
        {
            found = true;
        } else {
            return None;
        }
    }
    found.then_some(coeff)
}

fn replace_sqrt_exp(
    expr: &Expr,
    var: &SymbolId,
    sqrt_target: &Expr,
    u: &Expr,
    u2_minus_c: &Expr,
    inv_d: &Rat,
) -> Option<Expr> {
    if expr == sqrt_target {
        return Some(u.clone());
    }
    if let Some((Expr::Const(MathConst::E), slope)) = base_exp_term(expr, var) {
        let k = slope.numer().to_i64()?;
        let pow_u = if k == 1 {
            u2_minus_c.clone()
        } else {
            Expr::pow(u2_minus_c.clone(), Expr::int(k))
        };
        if inv_d.is_one() {
            return Some(pow_u);
        }
        let scale = inv_d.checked_pow(i32::try_from(k).ok()?).ok()?;
        return Some(Expr::mul(vec![rat_to_expr(&scale), pow_u]));
    }
    match expr {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| replace_sqrt_exp(x, var, sqrt_target, u, u2_minus_c, inv_d))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| replace_sqrt_exp(x, var, sqrt_target, u, u2_minus_c, inv_d))
                .collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            replace_sqrt_exp(a, var, sqrt_target, u, u2_minus_c, inv_d)?,
            replace_sqrt_exp(b, var, sqrt_target, u, u2_minus_c, inv_d)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_sqrt_exp(x, var, sqrt_target, u, u2_minus_c, inv_d))
                .collect::<Option<Vec<_>>>()?,
        )),
        _ => Some(expr.clone()),
    }
}

fn try_sqrt_exp_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    let Some((sqrt_expr, c, d)) = find_sqrt_affine_exp(expr, var) else {
        return Ok(None);
    };
    let u = fresh(var, &[expr]);
    let u_sym = Expr::Symbol(u.clone());
    let u2_minus_c = Expr::add(vec![
        Expr::pow(u_sym.clone(), Expr::int(2)),
        rat_to_expr(&c.neg_val()),
    ]);
    let Some(inv_d) = Rat::one().checked_div(&d).ok() else {
        return Ok(None);
    };
    let Some(body_u) = replace_sqrt_exp(expr, var, &sqrt_expr, &u_sym, &u2_minus_c, &inv_d) else {
        return Ok(None);
    };
    // `u^2 = c + d*e^x` => `dx = 2*u / (u^2 - c) du`.
    let dx_du = Expr::mul(vec![
        Expr::int(2),
        u_sym.clone(),
        Expr::pow(u2_minus_c, Expr::int(-1)),
    ]);
    let reduced = canon(&Expr::mul(vec![body_u, dx_du]))?;
    if reduced.free_symbols().contains(var) {
        return Ok(None);
    }
    let primitive = match basic(&reduced, &u, depth + 1)? {
        Some(p) => p,
        None => {
            let expanded = crate::canon::canon_expand(&reduced)?;
            let Some(p) = basic(&expanded, &u, depth + 1)? else {
                return Ok(None);
            };
            p
        }
    };
    let back = super::integrate::replace(&primitive, &u_sym, &sqrt_expr);
    let result = canon(&drop_positive_abs(&back, var))?;
    let half_d = d
        .checked_div(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::new(Int::one(), Int::from_i64(2)).unwrap_or_else(|_| Rat::one()));
    let differential = canon(&Expr::mul(vec![
        rat_to_expr(&half_d),
        Expr::pow(Expr::Const(MathConst::E), Expr::Symbol(var.clone())),
        Expr::pow(sqrt_expr.clone(), Expr::int(-1)),
    ]))?;
    Ok(Some(SubstTrace {
        var: u,
        inner: sqrt_expr,
        differential,
        reduced,
        primitive,
        result,
    }))
}

/// Tries exponential (`u = b^x`) and exponential-radical (`u = sqrt(c + d*e^x)`) substitutions.
pub(super) fn exp_subst_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    if let Some(trace) = try_sqrt_exp_trace(expr, var, depth)? {
        return Ok(Some(trace));
    }
    try_exp_base_trace(expr, var, depth)
}
