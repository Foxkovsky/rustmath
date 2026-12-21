//! Fractional-power, `n`-th root, and rationalizing-root (`u = root(k, a*x + b)`)
//! symbolic integration helpers.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, Rat};

use super::deriv_rules;
use super::integrate::{self, MAX_INTEGRATION_DEPTH, SubstTrace};

/// Expose the power-rule integrand before integrating a root.
pub(super) fn root_power_rewrite(expr: &Expr, var: &SymbolId) -> Option<Expr> {
    if let Some((base, exp, scale)) = extract_root_exp_power(expr, var) {
        let scaled = canon(&Expr::mul(vec![rat_to_expr(&scale), exp])).ok()?;
        return Some(Expr::pow(base, scaled));
    }
    if matches!(expr, Expr::Pow(_, exp) if **exp != Expr::int(-1)) {
        return None;
    }
    let exponent = if let Some((degree, sign)) = extract_symbolic_root_x(expr, var) {
        canon(&Expr::mul(vec![
            Expr::int(sign),
            Expr::pow(degree, Expr::int(-1)),
        ]))
        .ok()?
    } else {
        rat_to_expr(&extract_var_root_exponent(expr, var)?)
    };
    Some(Expr::pow(Expr::Symbol(var.clone()), exponent))
}

/// Direct table antiderivative for `root(k, x^m)`, `(root(k, x^m))^p`,
/// and symbolic `1 / root(n, x)` (`root(n, x)^(-1)`).
pub(crate) fn direct_root_power(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    // 1. Symbolic `root(n, x)^(-1)` where `n` is a free symbol independent of `var`:
    //    `∫ x^(-1/n) dx = n/(n - 1) * x^((n - 1)/n)` (guards `x > 0, n != 0, n != 1`).
    if let Some((n_sym, sign)) = extract_symbolic_root_x(expr, var) {
        let x = Expr::Symbol(var.clone());
        let exp = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![
                Expr::int(sign),
                Expr::pow(n_sym.clone(), Expr::int(-1)),
            ]),
        ]);
        let coeff = Expr::pow(exp.clone(), Expr::int(-1));
        let ans = Expr::mul(vec![coeff, Expr::pow(x, exp)]);
        return Ok(Some(canon(&ans)?));
    }
    // 2. Concrete rational power `root(k, x^m)^p` -> `x^(m*p/k)` for integer `k >= 2`, `m != 0`.
    if let Some(ans) = direct_root_exp_power(expr, var)? {
        return Ok(Some(ans));
    }
    let Some(q) = extract_var_root_exponent(expr, var) else {
        return Ok(None);
    };
    if q == Rat::from_i64(-1) {
        let abs_x = Expr::func(FuncKind::Abs, vec![Expr::Symbol(var.clone())]);
        return Ok(Some(canon(&Expr::ln(abs_x))?));
    }
    let next = q
        .checked_add(&Rat::one())
        .map_err(crate::canon::eval::to_unsupported)?;
    let recip = next
        .checked_recip()
        .map_err(crate::canon::eval::to_unsupported)?;
    let ans = Expr::mul(vec![
        rat_to_expr(&recip),
        Expr::pow(Expr::Symbol(var.clone()), rat_to_expr(&next)),
    ]);
    Ok(Some(canon(&ans)?))
}

/// Rationalizing substitution `u = root(k, a*x + b)` (`k in 2..=4`) emitting a full `SubstTrace`.
/// Handles `e^(cbrt(x))`, `x / cbrt(x + 1)`, `asin(sqrt(x)) / sqrt(1 - x)`, etc.
pub(crate) fn rationalizing_root_trace(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    if depth >= MAX_INTEGRATION_DEPTH
        || matches!(expr, Expr::Add(_))
        || contains_log(expr)
        || super::integrate_weierstrass::integrate(expr, var)?.is_some()
    {
        return Ok(None);
    }
    let mut x_dens = Vec::new();
    collect_x_root_denoms(expr, var, &mut x_dens, 0);
    x_dens.sort_unstable();
    x_dens.dedup();
    if x_dens.len() >= 2
        && let Some(trace) = try_lcm_x_root_subst(expr, var, depth)?
    {
        return Ok(Some(trace));
    }
    let mut roots = Vec::new();
    collect_linear_roots(expr, var, &mut roots, 0);
    for (k, a, b, root_expr) in &roots {
        if let Some(trace) = try_linear_root_subst(expr, var, *k, a, b, root_expr, depth)? {
            return Ok(Some(trace));
        }
    }
    try_lcm_x_root_subst(expr, var, depth)
}

/// Rationalizing substitution `u = x^(1/L)` (`L = lcm` of fractional root degrees in `x`, `2 <= L <= 6`).
/// Handles `1/(sqrt(x)-cbrt(x))`, `x^(2/3)/(x+1)`, `1/((x-1)x^(3/4))`, `1/((cbrt(x)+4)sqrt(x))`.
fn try_lcm_x_root_subst(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    let mut dens = Vec::new();
    collect_x_root_denoms(expr, var, &mut dens, 0);
    let mut lcm = 1i64;
    for d in dens {
        let g = gcd_i64(lcm, d);
        lcm = lcm.saturating_mul(d / g);
        if lcm > 6 {
            return Ok(None);
        }
    }
    if lcm < 2 {
        return Ok(None);
    }
    let u = integrate::fresh(var, &[expr]);
    let u_sym = Expr::Symbol(u.clone());
    let x_sym = Expr::Symbol(var.clone());
    let x_of_u = Expr::pow(u_sym.clone(), Expr::int(lcm));
    let dx_du = Expr::mul(vec![
        Expr::int(lcm),
        Expr::pow(u_sym.clone(), Expr::int(lcm - 1)),
    ]);
    let replaced = replace_x_roots_with_u(expr, var, &u_sym, lcm)?;
    if replaced.free_symbols().contains(var) {
        return Ok(None);
    }
    let reduced = canon(&Expr::mul(vec![replaced, dx_du]))?;
    let reduced = crate::canon::canon_expand(&reduced).unwrap_or(reduced);
    let Some(primitive) = integrate::basic(&reduced, &u, depth + 1)? else {
        return Ok(None);
    };
    let root_expr = if lcm == 2 {
        Expr::func(FuncKind::Sqrt, vec![x_sym])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(lcm), x_sym])
    };
    let (differential, _) = deriv_rules::differentiate(&root_expr, var)?;
    let differential = canon(&differential)?;
    let _ = x_of_u;
    let back = integrate::replace(&primitive, &u_sym, &root_expr);
    let result = canon(&super::integrate_kernel::drop_positive_abs(&back, var))?;
    Ok(Some(SubstTrace {
        var: u,
        inner: root_expr,
        differential,
        reduced,
        primitive,
        result,
    }))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.abs().max(1)
}

fn collect_x_root_denoms(expr: &Expr, var: &SymbolId, out: &mut Vec<i64>, depth: usize) {
    if depth > 24 || out.len() >= 8 {
        return;
    }
    let x = Expr::Symbol(var.clone());
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.as_slice() == [x.clone()] => out.push(2),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            if let Expr::Int(v) = &a[0]
                && let Some(d) = v.to_i64().filter(|&d| (2..=6).contains(&d))
                && (a[1] == x
                    || matches!(&a[1], Expr::Pow(b, e) if b.as_ref() == &x && as_rat(e).is_some_and(|r| r.is_integer())))
            {
                out.push(d);
            }
        }
        Expr::Pow(b, e) if b.as_ref() == &x => {
            if let Some(r) = as_rat(e)
                && let Some(d) = r.denom().to_i64().filter(|&d| (2..=6).contains(&d))
            {
                out.push(d);
            }
        }
        Expr::Pow(b, e) => {
            collect_x_root_denoms(b, var, out, depth + 1);
            collect_x_root_denoms(e, var, out, depth + 1);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_x_root_denoms(item, var, out, depth + 1);
            }
        }
        _ => {}
    }
}

fn replace_x_roots_with_u(
    expr: &Expr,
    var: &SymbolId,
    u: &Expr,
    lcm: i64,
) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if expr == &x {
        return Ok(Expr::pow(u.clone(), Expr::int(lcm)));
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.as_slice() == [x.clone()] => {
            Ok(Expr::pow(u.clone(), Expr::int(lcm / 2)))
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            Ok(replace_root_node(a, &x, u, lcm).unwrap_or_else(|| expr.clone()))
        }
        Expr::Pow(b, e) if b.as_ref() == &x => {
            if let Some(r) = as_rat(e)
                && let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64())
                && d >= 1
                && lcm % d == 0
            {
                return Ok(Expr::pow(u.clone(), Expr::int(n * (lcm / d))));
            }
            Ok(Expr::pow(
                replace_x_roots_with_u(b, var, u, lcm)?,
                replace_x_roots_with_u(e, var, u, lcm)?,
            ))
        }
        Expr::Pow(b, e) => Ok(Expr::pow(
            replace_x_roots_with_u(b, var, u, lcm)?,
            replace_x_roots_with_u(e, var, u, lcm)?,
        )),
        Expr::Add(xs) => Ok(Expr::add(
            xs.iter()
                .map(|c| replace_x_roots_with_u(c, var, u, lcm))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Mul(xs) => Ok(Expr::mul(
            xs.iter()
                .map(|c| replace_x_roots_with_u(c, var, u, lcm))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Func(k, xs) => Ok(Expr::func(
            *k,
            xs.iter()
                .map(|c| replace_x_roots_with_u(c, var, u, lcm))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        other => Ok(other.clone()),
    }
}

fn replace_root_node(a: &[Expr], x: &Expr, u: &Expr, lcm: i64) -> Option<Expr> {
    let Expr::Int(v) = &a[0] else { return None };
    let d = v.to_i64().filter(|&d| d >= 2 && lcm % d == 0)?;
    if &a[1] == x {
        return Some(Expr::pow(u.clone(), Expr::int(lcm / d)));
    }
    if let Expr::Pow(b, e) = &a[1]
        && b.as_ref() == x
        && let Some(m) = as_rat(e)
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
    {
        return Some(Expr::pow(u.clone(), Expr::int(m * (lcm / d))));
    }
    None
}

fn contains_log(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln | FuncKind::Log | FuncKind::Log10, _)
    ) || expr.any_child(contains_log)
}

fn try_linear_root_subst(
    expr: &Expr,
    var: &SymbolId,
    k: i64,
    a: &Rat,
    b: &Rat,
    root_expr: &Expr,
    depth: usize,
) -> Result<Option<SubstTrace>, Unsupported> {
    let u = integrate::fresh(var, &[expr, root_expr]);
    let u_sym = Expr::Symbol(u.clone());
    // `u = root(k, a*x + b)` => `a*x + b = u^k` => `x = (u^k - b) / a`, `dx = (k/a) * u^(k-1) du`.
    let u_pow_k = Expr::pow(u_sym.clone(), Expr::int(k));
    let inv_a = a
        .checked_recip()
        .map_err(crate::canon::eval::to_unsupported)?;
    let x_of_u = canon(&Expr::mul(vec![
        rat_to_expr(&inv_a),
        Expr::add(vec![u_pow_k, rat_to_expr(&b.neg_val())]),
    ]))?;
    let k_over_a = Rat::from_i64(k)
        .checked_mul(&inv_a)
        .map_err(crate::canon::eval::to_unsupported)?;
    let dx_du = canon(&Expr::mul(vec![
        rat_to_expr(&k_over_a),
        Expr::pow(u_sym.clone(), Expr::int(k - 1)),
    ]))?;

    let replaced_root = integrate::replace(expr, root_expr, &u_sym);
    let subbed = super::limits_helpers::substitute(&replaced_root, var, &x_of_u);
    if subbed.free_symbols().contains(var) {
        return Ok(None);
    }
    let reduced = canon(&Expr::mul(vec![subbed, dx_du]))?;
    let reduced = crate::canon::canon_expand(&reduced).unwrap_or(reduced);
    let Some(primitive) = integrate::basic(&reduced, &u, depth + 1)? else {
        return Ok(None);
    };
    let (differential, _) = deriv_rules::differentiate(root_expr, var)?;
    let differential = canon(&differential)?;
    let back = integrate::replace(&primitive, &u_sym, root_expr);
    let result = canon(&super::integrate_kernel::drop_positive_abs(&back, var))?;
    Ok(Some(SubstTrace {
        var: u,
        inner: root_expr.clone(),
        differential,
        reduced,
        primitive,
        result,
    }))
}

/// Collects distinct `sqrt(a*x + b)` or `root(k, a*x + b)` (`k in 2..=4`) subexpressions.
fn collect_linear_roots(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<(i64, Rat, Rat, Expr)>,
    depth: usize,
) {
    if depth > 24 || out.len() >= 4 {
        return;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Some((a, b)) = integrate::linear_slope(&args[0], var)
                && !a.is_zero()
                && !out.iter().any(|(_, _, _, e)| e == expr)
            {
                out.push((2, a, b, expr.clone()));
            }
            collect_linear_roots(&args[0], var, out, depth + 1);
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            if let Expr::Int(v) = &args[0]
                && let Some(k) = v.to_i64().filter(|k| (2..=4).contains(k))
                && let Some((a, b)) = integrate::linear_slope(&args[1], var)
                && !a.is_zero()
                && !out.iter().any(|(_, _, _, e)| e == expr)
            {
                out.push((k, a, b, expr.clone()));
            }
            collect_linear_roots(&args[1], var, out, depth + 1);
        }
        Expr::Pow(base, exp) => {
            collect_linear_roots(base, var, out, depth + 1);
            collect_linear_roots(exp, var, out, depth + 1);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_linear_roots(item, var, out, depth + 1);
            }
        }
        _ => {}
    }
}

fn extract_symbolic_root_x(expr: &Expr, var: &SymbolId) -> Option<(Expr, i64)> {
    match expr {
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && args[1] == Expr::Symbol(var.clone())
                && !args[0].free_symbols().is_empty()
                && !args[0].free_symbols().contains(var) =>
        {
            Some((args[0].clone(), 1))
        }
        Expr::Pow(base, exp) if *exp.as_ref() == Expr::int(-1) => {
            let (n, s) = extract_symbolic_root_x(base, var)?;
            Some((n, -s))
        }
        _ => None,
    }
}

fn extract_var_root_exponent(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    let x = Expr::Symbol(var.clone());
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let k = match &args[0] {
                Expr::Int(v) => v.to_i64().filter(|&d| d >= 2)?,
                _ => return None,
            };
            let m = var_power(&args[1], &x)?;
            // Even root of even power equals `|x|^(m/k)`, never `x^(m/k)`.
            if k % 2 == 0 && m.numer().to_i64().is_none_or(|v| v % 2 == 0) {
                return None;
            }
            m.checked_div(&Rat::from_i64(k)).ok()
        }
        Expr::Pow(base, exp) => {
            let inner = extract_var_root_exponent(base, var)?;
            let p = as_rat(exp)?;
            inner.checked_mul(&p).ok()
        }
        _ => None,
    }
}

fn direct_root_exp_power(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((base, exp, scale)) = extract_root_exp_power(expr, var) else {
        return Ok(None);
    };
    let scaled_exp = canon(&Expr::mul(vec![rat_to_expr(&scale), exp]))?;
    let Some(slope) = integrate::linear_slope_const(&scaled_exp, var) else {
        return Ok(None);
    };
    if slope.is_zero() {
        return Ok(None);
    }
    let inv_slope = slope
        .checked_recip()
        .map_err(crate::canon::eval::to_unsupported)?;
    let pow_expr = Expr::pow(base.clone(), scaled_exp);
    let denom = if matches!(base, Expr::Const(crate::ast::MathConst::E)) {
        rat_to_expr(&inv_slope)
    } else {
        Expr::mul(vec![
            rat_to_expr(&inv_slope),
            Expr::pow(Expr::ln(base), Expr::int(-1)),
        ])
    };
    Ok(Some(canon(&Expr::mul(vec![denom, pow_expr]))?))
}

fn extract_root_exp_power(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Rat)> {
    match expr {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let k = match &args[0] {
                Expr::Int(v) => v.to_i64().filter(|&d| d >= 2)?,
                _ => return None,
            };
            let Expr::Pow(base, exp) = &args[1] else {
                return None;
            };
            let pos_const = matches!(
                base.as_ref(),
                Expr::Const(crate::ast::MathConst::E | crate::ast::MathConst::Pi)
            ) || as_rat(base).is_some_and(|r| r.is_positive() && !r.is_one());
            if !pos_const || !exp.free_symbols().contains(var) {
                return None;
            }
            Some((
                base.as_ref().clone(),
                exp.as_ref().clone(),
                Rat::new(Int::from_i64(1), Int::from_i64(k)).ok()?,
            ))
        }
        Expr::Pow(inner, outer_exp) => {
            let (base, exp, inner_scale) = extract_root_exp_power(inner, var)?;
            let p = as_rat(outer_exp)?;
            if p.is_zero() {
                return None;
            }
            Some((base, exp, inner_scale.checked_mul(&p).ok()?))
        }
        _ => None,
    }
}

fn var_power(expr: &Expr, x: &Expr) -> Option<Rat> {
    if expr == x {
        return Some(Rat::one());
    }
    if let Expr::Pow(base, exp) = expr
        && base.as_ref() == x
    {
        return as_rat(exp).filter(|r| !r.is_zero() && r.denom() == Int::one());
    }
    None
}
