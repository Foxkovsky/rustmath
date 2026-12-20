//! Companion helpers for non-smooth function analysis: expanded parity,
//! fractional-root cusp discovery, and one-sided cusp/corner extrema.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Domain, Expr, ExtremumKind, FuncKind, Parity, SymbolId, Unsupported};
use crate::canon::canon_expand;
use crate::num::Int;

use super::functions::zeros;
use super::functions_domain::{const_rat_exp, in_domain};
use super::functions_extrema::value_at;

const MAX_CUSP_DEPTH: usize = 32;

/// Checks parity after expanding algebraic subexpressions (handles symmetric
/// radical sums like `root(3, (x+1)^2) + root(3, (x-1)^2)`).
pub(super) fn parity_expanded(function: &Expr, var: &SymbolId) -> Option<Parity> {
    let neg_var = Expr::mul(vec![Expr::int(-1), Expr::Symbol(var.clone())]);
    let reflected = super::ode::substitute(function, var, &neg_var);
    let base = expand_radicands(function).ok()?;
    let flipped = expand_radicands(&reflected).ok()?;
    if flipped == base {
        return Some(Parity::Even);
    }
    let neg_base = expand_radicands(&Expr::mul(vec![Expr::int(-1), base])).ok()?;
    if flipped == neg_base {
        return Some(Parity::Odd);
    }
    None
}

fn expand_radicands(expr: &Expr) -> Result<Expr, Unsupported> {
    expand_radicands_depth(expr, 0)
}

fn expand_radicands_depth(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > MAX_CUSP_DEPTH {
        return Ok(expr.clone());
    }
    let next = depth + 1;
    let rewritten = match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|e| expand_radicands_depth(e, next))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|e| expand_radicands_depth(e, next))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        Expr::Pow(b, e) => Expr::pow(
            expand_radicands_depth(b, next)?,
            expand_radicands_depth(e, next)?,
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|e| expand_radicands_depth(e, next))
                .collect::<Result<Vec<_>, _>>()?,
        ),
        other => other.clone(),
    };
    canon_expand(&rewritten)
}

/// Collects non-smooth cusp candidates from fractional powers/roots `u^(p/q)`
/// (`0 < p/q < 1`, `root(d, u)`) whose radicand vanishes inside `domain`.
pub(super) fn collect_cusp_points(
    expr: &Expr,
    var: &SymbolId,
    domain: &Domain,
    out: &mut Vec<Expr>,
) -> Result<(), Unsupported> {
    let mut candidates = Vec::new();
    collect_cusp_points_depth(expr, var, domain, &mut candidates, 0)?;
    let normalized = crate::canon::canon(expr).unwrap_or_else(|_| expr.clone());
    for point in candidates {
        if !is_smooth_nonzero_deriv(&normalized, var, &point) {
            out.push(point);
        }
    }
    Ok(())
}

fn is_smooth_nonzero_deriv(function: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let Some(fl) = super::functions_extrema::local_abs_branch(function, var, point, false, 0)
    else {
        return false;
    };
    let Some(fr) = super::functions_extrema::local_abs_branch(function, var, point, true, 0) else {
        return false;
    };
    let (Ok((dl, _)), Ok((dr, _))) = (
        super::deriv_rules::differentiate(&fl, var),
        super::deriv_rules::differentiate(&fr, var),
    ) else {
        return false;
    };
    let (Some(vl), Some(vr)) = (value_at(&dl, var, point), value_at(&dr, var, point)) else {
        return false;
    };
    vl == vr && !vl.is_zero()
}

fn collect_cusp_points_depth(
    expr: &Expr,
    var: &SymbolId,
    domain: &Domain,
    out: &mut Vec<Expr>,
    depth: usize,
) -> Result<(), Unsupported> {
    if depth > MAX_CUSP_DEPTH {
        return Ok(());
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt, args) if args.len() == 1 => {
            push_radicand_zeros(&args[0], var, domain, out)?;
            collect_cusp_points_depth(&args[0], var, domain, out, next)?;
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            push_radicand_zeros(&args[1], var, domain, out)?;
            collect_cusp_points_depth(&args[1], var, domain, out, next)?;
        }
        Expr::Pow(base, exp) => {
            if let Some(r) = const_rat_exp(exp)
                && r.is_positive()
                && !r.is_integer()
            {
                push_radicand_zeros(base, var, domain, out)?;
            }
            collect_cusp_points_depth(base, var, domain, out, next)?;
            collect_cusp_points_depth(exp, var, domain, out, next)?;
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_cusp_points_depth(item, var, domain, out, next)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn push_radicand_zeros(
    radicand: &Expr,
    var: &SymbolId,
    domain: &Domain,
    out: &mut Vec<Expr>,
) -> Result<(), Unsupported> {
    if !radicand.free_symbols().contains(var) {
        return Ok(());
    }
    for root in zeros(radicand, var)? {
        if in_domain(domain, var, &root) && is_interior_to_domain(domain, var, &root) {
            out.push(root);
        }
    }
    Ok(())
}

/// True when `point` is not a one-sided boundary of any `>= 0` or `> 0` domain constraint.
fn is_interior_to_domain(domain: &Domain, var: &SymbolId, point: &Expr) -> bool {
    use crate::ast::Constraint;
    for constraint in &domain.constraints {
        let expr = match constraint {
            Constraint::NonNegative(e) | Constraint::Positive(e) => e,
            _ => continue,
        };
        if !expr.free_symbols().contains(var) {
            continue;
        }
        if matches!(
            super::functions_extrema::sign_at(expr, var, point),
            Some(Ordering::Greater)
        ) {
            continue;
        }
        let left_ok = matches!(
            leading_order_sign(expr, var, point, false, 0),
            Some((_, Ordering::Greater))
        );
        let right_ok = matches!(
            leading_order_sign(expr, var, point, true, 0),
            Some((_, Ordering::Greater))
        );
        if !(left_ok && right_ok) {
            return false;
        }
    }
    true
}

/// True when `point` sits on an `abs` zero or fractional-root zero inside `function`.
pub(super) fn is_non_smooth_point(function: &Expr, var: &SymbolId, point: &Expr) -> bool {
    is_non_smooth_depth(function, var, point, 0)
}

fn is_non_smooth_depth(function: &Expr, var: &SymbolId, point: &Expr, depth: usize) -> bool {
    if depth > MAX_CUSP_DEPTH {
        return false;
    }
    let next = depth + 1;
    match function {
        Expr::Func(FuncKind::Abs | FuncKind::Sqrt, args) if args.len() == 1 => {
            value_at(&args[0], var, point).is_some_and(|v| v.is_zero())
                || is_non_smooth_depth(&args[0], var, point, next)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            value_at(&args[1], var, point).is_some_and(|v| v.is_zero())
                || is_non_smooth_depth(&args[1], var, point, next)
        }
        Expr::Pow(base, exp) => {
            let frac = const_rat_exp(exp).is_some_and(|r| r.is_positive() && !r.is_integer());
            (frac && value_at(base, var, point).is_some_and(|v| v.is_zero()))
                || is_non_smooth_depth(base, var, point, next)
                || is_non_smooth_depth(exp, var, point, next)
        }
        other => other.any_child(|c| is_non_smooth_depth(c, var, point, next)),
    }
}

/// Classifies a local extremum at a corner, vertical cusp, or `C^1` `abs`/radical zero
/// using exact one-sided local sign analysis.
pub(super) fn non_smooth_extremum_kind(
    function: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Option<ExtremumKind> {
    let fl = super::functions_extrema::local_abs_branch(function, var, point, false, 0)?;
    let fr = super::functions_extrema::local_abs_branch(function, var, point, true, 0)?;
    let dl = super::deriv_rules::differentiate(&fl, var).ok()?.0;
    let dr = super::deriv_rules::differentiate(&fr, var).ok()?.0;
    let sl = local_expr_side_sign(&dl, var, point, false, 0)?;
    let sr = local_expr_side_sign(&dr, var, point, true, 0)?;
    match (sl, sr) {
        (Ordering::Less, Ordering::Greater) => Some(ExtremumKind::LocalMin),
        (Ordering::Greater, Ordering::Less) => Some(ExtremumKind::LocalMax),
        _ => None,
    }
}

fn local_expr_side_sign(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<Ordering> {
    leading_order_sign(expr, var, point, right, depth).map(|(_, s)| s)
}

fn leading_order_sign(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(crate::num::Rat, Ordering)> {
    use crate::num::Rat;
    if depth > 24 {
        return None;
    }
    if let Some(ord) = super::functions_extrema::sign_at(expr, var, point)
        && ord != Ordering::Equal
    {
        return Some((Rat::zero(), ord));
    }
    match expr {
        Expr::Add(items) => leading_add_order_sign(expr, items, var, point, right, depth + 1),
        Expr::Mul(items) => leading_mul_order_sign(items, var, point, right, depth + 1),
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let (o, _) = leading_order_sign(&args[0], var, point, right, depth + 1)?;
            Some((o, Ordering::Greater))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (o, s) = leading_order_sign(&args[0], var, point, right, depth + 1)?;
            let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
            (s == Ordering::Greater).then_some((o.checked_mul(&half).ok()?, Ordering::Greater))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = match &args[0] {
                Expr::Int(v) => v.to_i64().filter(|&d| d >= 2)?,
                _ => return None,
            };
            let (o, s) = leading_order_sign(&args[1], var, point, right, depth + 1)?;
            let inv = Rat::new(Int::from_i64(1), Int::from_i64(deg)).ok()?;
            if deg % 2 == 0 {
                (s == Ordering::Greater).then_some((o.checked_mul(&inv).ok()?, Ordering::Greater))
            } else {
                Some((o.checked_mul(&inv).ok()?, s))
            }
        }
        Expr::Pow(base, exp) => leading_pow_order_sign(base, exp, var, point, right, depth + 1),
        _ => smooth_taylor_order_sign(expr, var, point, right),
    }
}

fn leading_add_order_sign(
    expr: &Expr,
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(crate::num::Rat, Ordering)> {
    let mut best: Option<(crate::num::Rat, Ordering)> = None;
    for item in items {
        let Some((o, s)) = leading_order_sign(item, var, point, right, depth) else {
            if *item == Expr::int(0) {
                continue;
            }
            return None;
        };
        match &best {
            None => best = Some((o, s)),
            Some((bo, _)) if o < *bo => best = Some((o, s)),
            Some((bo, bs)) if o == *bo && s != *bs => {
                return smooth_taylor_order_sign(expr, var, point, right);
            }
            Some(_) => {}
        }
    }
    best
}

fn leading_mul_order_sign(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(crate::num::Rat, Ordering)> {
    let mut order = crate::num::Rat::zero();
    let mut sign = Ordering::Greater;
    for item in items {
        let (o, s) = leading_order_sign(item, var, point, right, depth)?;
        order = order.checked_add(&o).ok()?;
        sign = if sign == s {
            Ordering::Greater
        } else {
            Ordering::Less
        };
    }
    Some((order, sign))
}

fn leading_pow_order_sign(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(crate::num::Rat, Ordering)> {
    let q = const_rat_exp(exp)?;
    let (o, s) = leading_order_sign(base, var, point, right, depth)?;
    let even_den = q
        .denom()
        .checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|r| r.is_zero());
    let even_num = q
        .numer()
        .checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|r| r.is_zero());
    let out_s = match s {
        Ordering::Greater => Ordering::Greater,
        Ordering::Less if !even_den => {
            if even_num {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        }
        _ => return None,
    };
    Some((o.checked_mul(&q).ok()?, out_s))
}

fn smooth_taylor_order_sign(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<(crate::num::Rat, Ordering)> {
    let mut cur = expr.clone();
    for order in 0..=4usize {
        match super::functions_extrema::sign_at(&cur, var, point)? {
            Ordering::Equal => cur = super::deriv_rules::differentiate(&cur, var).ok()?.0,
            sign => {
                let s = if !right && order % 2 == 1 {
                    sign.reverse()
                } else {
                    sign
                };
                return Some((crate::num::Rat::from_i64(order as i64), s));
            }
        }
    }
    None
}
