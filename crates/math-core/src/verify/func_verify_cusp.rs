//! Independent verifier for non-smooth critical points (sharp corners,
//! vertical cusps, and `C^1` stationary `abs`/fractional-power zeros).
//!
//! Uses only exact one-sided local branches and exact symbolic sign/order
//! analysis — zero floating-point heuristics.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Domain, Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::domain_check::substitute_expr;
use super::func_verify::{exact_sign, is_abs_corner};
use super::func_verify_poles::local_abs_branch;
use super::{diff, eval, exact_eval};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SideDeriv {
    Zero,
    Finite(Ordering),
    Cusp(Ordering),
}

/// True when `point` is a fractional-power/root cusp or `abs` zero in `expr`.
pub(super) fn is_non_smooth_site(expr: &Expr, var: &SymbolId, point: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    if is_abs_corner(expr, var, point, 0) {
        return true;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            vanishes(&args[0], var, point) || is_non_smooth_site(&args[0], var, point, depth + 1)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            vanishes(&args[1], var, point) || is_non_smooth_site(&args[1], var, point, depth + 1)
        }
        Expr::Pow(base, exp) => {
            let frac = exact_eval::constant_rational(exp)
                .is_some_and(|r| r.is_positive() && !r.is_integer());
            (frac && vanishes(base, var, point))
                || is_non_smooth_site(base, var, point, depth + 1)
                || is_non_smooth_site(exp, var, point, depth + 1)
        }
        other => other.any_child(|c| is_non_smooth_site(c, var, point, depth + 1)),
    }
}

/// Certifies a non-smooth critical point: sharp corner (`f'_- != f'_+`),
/// vertical cusp (`|f'| -> inf`), or `C^1` stationary zero (`f'_- = f'_+ = 0`).
pub(super) fn is_verified_non_smooth_critical(
    function: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> bool {
    if !is_non_smooth_site(function, var, point, 0) {
        return false;
    }
    let (Some(fl), Some(fr)) = (
        local_abs_branch(function, var, point, false, 0),
        local_abs_branch(function, var, point, true, 0),
    ) else {
        return false;
    };
    if !(is_side_defined(&fl, var, point, false, 0) && is_side_defined(&fr, var, point, true, 0)) {
        return false;
    }
    let (Ok(dl), Ok(dr)) = (diff::differentiate(&fl, var), diff::differentiate(&fr, var)) else {
        return false;
    };
    let (Some(sl), Some(sr)) = (
        classify_branch_deriv(&dl, var, point, false),
        classify_branch_deriv(&dr, var, point, true),
    ) else {
        return false;
    };
    match (sl, sr) {
        (SideDeriv::Cusp(_), _) | (_, SideDeriv::Cusp(_)) => true,
        (SideDeriv::Zero, SideDeriv::Zero) => true,
        (SideDeriv::Zero, SideDeriv::Finite(_)) | (SideDeriv::Finite(_), SideDeriv::Zero) => true,
        (SideDeriv::Finite(a), SideDeriv::Finite(b)) if a != b => true,
        (SideDeriv::Finite(_), SideDeriv::Finite(_)) => {
            let diff_at = substitute_expr(
                &Expr::add(vec![dl, Expr::mul(vec![Expr::int(-1), dr])]),
                var,
                point,
            );
            exact_sign(&diff_at).is_some_and(|s| s != Ordering::Equal)
        }
    }
}

/// Certifies a local extremum at a corner, cusp, or `C^1` `abs`/fractional zero.
pub(super) fn verified_non_smooth_extremum(
    function: &Expr,
    var: &SymbolId,
    point: &Expr,
    minimum: bool,
) -> bool {
    let (Some(fl), Some(fr)) = (
        local_abs_branch(function, var, point, false, 0),
        local_abs_branch(function, var, point, true, 0),
    ) else {
        return false;
    };
    if !(is_side_defined(&fl, var, point, false, 0) && is_side_defined(&fr, var, point, true, 0)) {
        return false;
    }
    let (Some(sl), Some(sr)) = (
        one_sided_slope_sign(&fl, var, point, false),
        one_sided_slope_sign(&fr, var, point, true),
    ) else {
        return false;
    };
    if minimum {
        sl == Ordering::Less && sr == Ordering::Greater
    } else {
        sl == Ordering::Greater && sr == Ordering::Less
    }
}

fn one_sided_slope_sign(
    branch: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<Ordering> {
    let d1 = diff::differentiate(branch, var).ok()?;
    let (_, sign) = leading_term_order_sign(&d1, var, point, right, 0)?;
    Some(sign)
}

fn classify_branch_deriv(
    deriv: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<SideDeriv> {
    let (order, sign) = leading_term_order_sign(deriv, var, point, right, 0)?;
    if order.is_negative() {
        Some(SideDeriv::Cusp(sign))
    } else if order.is_positive() {
        Some(SideDeriv::Zero)
    } else {
        Some(SideDeriv::Finite(sign))
    }
}

/// Computes exact `(vanishing_order, local_sign)` of `expr` as `x -> point±`,
/// where `expr(x) ~ c * |x - point|^order` (`order < 0` => cusp pole, `order > 0` => zero,
/// `order == 0` => finite nonzero). Handles `(x-1)^(-4/3) * (x-1) => order = -1/3` and
/// `(2-x^2)^(-3/2) * (2-x^2)^2 => order = +1/2`.
fn leading_term_order_sign(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(Rat, Ordering)> {
    if depth > 24 {
        return None;
    }
    let at = substitute_expr(expr, var, point);
    if let Some(s @ (Ordering::Greater | Ordering::Less)) = exact_sign(&at)
        && is_side_defined(expr, var, point, right, depth)
    {
        return Some((Rat::zero(), s));
    }
    match expr {
        Expr::Mul(items) => leading_mul_term(items, var, point, right, depth + 1),
        Expr::Add(items) => leading_add_term(expr, items, var, point, right, depth + 1),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (o, s) = leading_term_order_sign(&args[0], var, point, right, depth + 1)?;
            let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
            (s == Ordering::Greater).then_some((o.checked_mul(&half).ok()?, Ordering::Greater))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = exact_eval::as_int(&args[0])?.to_i64().filter(|&d| d >= 2)?;
            let (o, s) = leading_term_order_sign(&args[1], var, point, right, depth + 1)?;
            let inv = Rat::new(Int::from_i64(1), Int::from_i64(deg)).ok()?;
            if deg % 2 == 0 {
                (s == Ordering::Greater).then_some((o.checked_mul(&inv).ok()?, Ordering::Greater))
            } else {
                Some((o.checked_mul(&inv).ok()?, s))
            }
        }
        Expr::Pow(base, exp) => leading_pow_term(base, exp, var, point, right, depth + 1),
        _ => smooth_taylor_order_sign(expr, var, point, right),
    }
}

fn leading_mul_term(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(Rat, Ordering)> {
    let mut order = Rat::zero();
    let mut sign = Ordering::Greater;
    for item in items {
        let (o, s) = leading_term_order_sign(item, var, point, right, depth)?;
        order = order.checked_add(&o).ok()?;
        sign = combine_sign(sign, s);
    }
    Some((order, sign))
}

fn leading_add_term(
    expr: &Expr,
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(Rat, Ordering)> {
    let mut min_order: Option<(Rat, Ordering)> = None;
    for item in items {
        let Some((o, s)) = leading_term_order_sign(item, var, point, right, depth) else {
            if eval::eval_diff_is_zero(item, &Expr::int(0))
                && is_side_defined(item, var, point, right, depth)
            {
                continue;
            }
            return None;
        };
        match &min_order {
            None => min_order = Some((o, s)),
            Some((prev_o, _)) if o < *prev_o => min_order = Some((o, s)),
            Some((prev_o, prev_s)) if o == *prev_o && s != *prev_s => {
                return smooth_taylor_order_sign(expr, var, point, right);
            }
            Some(_) => {}
        }
    }
    min_order
}

fn leading_pow_term(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<(Rat, Ordering)> {
    let q = exact_eval::constant_rational(exp)?;
    let (o, s) = leading_term_order_sign(base, var, point, right, depth)?;
    let even_den = is_even_int(&q.denom());
    let even_num = is_even_int(&q.numer());
    let out_sign = match s {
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
    Some((o.checked_mul(&q).ok()?, out_sign))
}

fn smooth_taylor_order_sign(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<(Rat, Ordering)> {
    if !is_side_defined(expr, var, point, right, 0) {
        return None;
    }
    let mut current = expr.clone();
    for order in 0..=6usize {
        let at = substitute_expr(&current, var, point);
        if let Some(sign) = exact_sign(&at) {
            if sign != Ordering::Equal {
                let side_sign = if !right && order % 2 == 1 {
                    sign.reverse()
                } else {
                    sign
                };
                return Some((Rat::from_i64(order as i64), side_sign));
            }
        } else if !is_zero_const_with_roots(&at, 0) {
            return None;
        }
        current = diff::differentiate(&current, var).ok()?;
    }
    None
}

fn vanishes(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(expr, var, point);
    exact_sign(&at) == Some(Ordering::Equal)
        || eval::constant_value(&at).is_some_and(|v| v.is_zero())
        || is_zero_const_with_roots(&at, 0)
}

fn is_zero_const_with_roots(expr: &Expr, depth: usize) -> bool {
    if depth > 24 || !expr.free_symbols().is_empty() {
        return false;
    }
    if eval::constant_value(expr).is_some_and(|v| v.is_zero())
        || exact_sign(expr) == Some(Ordering::Equal)
    {
        return true;
    }
    match expr {
        Expr::Add(items) => items.iter().all(|i| is_zero_const_with_roots(i, depth + 1)),
        Expr::Mul(items) => {
            items.iter().any(|i| is_zero_const_with_roots(i, depth + 1))
                && items.iter().all(|i| {
                    is_zero_const_with_roots(i, depth + 1)
                        || exact_sign(i).is_some()
                        || super::rat_interval::is_finite_real_const(i, 0)
                })
        }
        Expr::Pow(base, exp) => {
            exact_eval::constant_rational(exp).is_some_and(|r| r.is_positive())
                && is_zero_const_with_roots(base, depth + 1)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            is_zero_const_with_roots(&args[0], depth + 1)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            exact_eval::as_int(&args[0]).is_some_and(|d| d.is_positive())
                && is_zero_const_with_roots(&args[1], depth + 1)
        }
        _ => false,
    }
}

/// Checks `f(point) == target` including constant odd-root simplifications (e.g., `root(3, 4) + root(3, 0) == root(3, 4)`).
pub(super) fn value_matches_with_roots(value: &Expr, target: &Expr) -> bool {
    let real = Domain::real();
    super::calc_deriv_equiv::equivalent_in_domain(value, target, &real)
}

fn is_even_int(v: &Int) -> bool {
    v.checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|r| r.is_zero())
}

fn combine_sign(a: Ordering, b: Ordering) -> Ordering {
    match (a, b) {
        (Ordering::Greater, Ordering::Greater) | (Ordering::Less, Ordering::Less) => {
            Ordering::Greater
        }
        _ => Ordering::Less,
    }
}

#[derive(Clone, Copy)]
struct SideCtx<'a> {
    var: &'a SymbolId,
    point: &'a Expr,
    right: bool,
}

pub(super) fn is_side_defined(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> bool {
    let ctx = SideCtx { var, point, right };
    side_defined(expr, ctx, depth)
}

fn side_defined(expr: &Expr, ctx: SideCtx<'_>, depth: usize) -> bool {
    if depth > 24 {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(|i| side_defined(i, ctx, next)),
        Expr::Pow(base, exp) => {
            side_defined(base, ctx, next)
                && side_defined(exp, ctx, next)
                && pow_side_defined(base, exp, ctx, next)
        }
        Expr::Func(kind, args) => {
            args.iter().all(|a| side_defined(a, ctx, next))
                && func_side_defined(*kind, args, ctx, next)
        }
        _ => false,
    }
}

fn pow_side_defined(base: &Expr, exp: &Expr, ctx: SideCtx<'_>, depth: usize) -> bool {
    let Some(q) = exact_eval::constant_rational(exp) else {
        return side_pos(base, ctx, depth);
    };
    if q.is_zero() {
        return side_nonzero(base, ctx, depth);
    }
    if !is_even_int(&q.denom()) {
        return q.is_positive() || side_nonzero(base, ctx, depth);
    }
    if q.is_positive() {
        side_nonneg(base, ctx, depth)
    } else {
        side_pos(base, ctx, depth)
    }
}

fn func_side_defined(kind: FuncKind, args: &[Expr], ctx: SideCtx<'_>, depth: usize) -> bool {
    match (kind, args) {
        (FuncKind::Sqrt, [arg]) => side_nonneg(arg, ctx, depth),
        (FuncKind::Root, [deg_expr, arg]) => exact_eval::as_int(deg_expr)
            .and_then(|v| v.to_i64())
            .filter(|&d| d >= 2)
            .is_some_and(|deg| deg % 2 == 1 || side_nonneg(arg, ctx, depth)),
        (FuncKind::Ln | FuncKind::Log | FuncKind::Log10, [arg]) => side_pos(arg, ctx, depth),
        (FuncKind::Log, [arg, base]) => {
            let bm1 = Expr::add(vec![base.clone(), Expr::int(-1)]);
            side_pos(arg, ctx, depth)
                && side_pos(base, ctx, depth)
                && side_nonzero(&bm1, ctx, depth)
        }
        (FuncKind::Asin | FuncKind::Acos, [arg]) => {
            let (lo, hi) = unit_bounds(arg);
            side_nonneg(&hi, ctx, depth) && side_nonneg(&lo, ctx, depth)
        }
        (FuncKind::Acosh, [arg]) => {
            side_nonneg(&Expr::add(vec![arg.clone(), Expr::int(-1)]), ctx, depth)
        }
        (FuncKind::Atanh, [arg]) => {
            let (lo, hi) = unit_bounds(arg);
            side_pos(&hi, ctx, depth) && side_pos(&lo, ctx, depth)
        }
        (FuncKind::Coth | FuncKind::Csch | FuncKind::Sign, [arg]) => side_nonzero(arg, ctx, depth),
        (FuncKind::Tan | FuncKind::Sec, [arg]) => {
            side_nonzero(&Expr::func(FuncKind::Cos, vec![arg.clone()]), ctx, depth)
        }
        (FuncKind::Cot | FuncKind::Csc, [arg]) => {
            side_nonzero(&Expr::func(FuncKind::Sin, vec![arg.clone()]), ctx, depth)
        }
        (
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Asinh
            | FuncKind::Abs,
            [_],
        ) => true,
        _ => false,
    }
}

fn unit_bounds(arg: &Expr) -> (Expr, Expr) {
    let neg = Expr::mul(vec![Expr::int(-1), arg.clone()]);
    (
        Expr::add(vec![Expr::int(1), arg.clone()]),
        Expr::add(vec![Expr::int(1), neg]),
    )
}

fn side_pos(expr: &Expr, ctx: SideCtx<'_>, depth: usize) -> bool {
    leading_term_order_sign(expr, ctx.var, ctx.point, ctx.right, depth)
        .is_some_and(|(_, s)| s == Ordering::Greater)
}

fn side_nonneg(expr: &Expr, ctx: SideCtx<'_>, depth: usize) -> bool {
    side_pos(expr, ctx, depth) || eval::eval_diff_is_zero(expr, &Expr::int(0))
}

fn side_nonzero(expr: &Expr, ctx: SideCtx<'_>, depth: usize) -> bool {
    leading_term_order_sign(expr, ctx.var, ctx.point, ctx.right, depth)
        .is_some_and(|(_, s)| matches!(s, Ordering::Greater | Ordering::Less))
}
