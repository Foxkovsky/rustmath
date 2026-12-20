//! Independent vertical-pole and single-side domain verification for function analysis.
//!
//! Every check fails closed: a vertical asymptote at `point` is certified only
//! when all intrinsic real-domain constraints hold simultaneously on at least
//! one punctured side (`point+` or `point-`) and the function provably diverges
//! on that same side.

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    Asymptote, AsymptoteKind, BaseSet, Constraint, Expr, FuncKind, MathConst, RelOp, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::domain_check::substitute_expr;
use super::func_verify::exact_sign;
use super::{diff, eval, rational_eval, trig_equiv};

/// Extracts the RHS `c` from an equation `var = c` (or returns `expr` directly).
pub(super) fn line_value(expr: &Expr, variable: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => {
            if matches!(left.as_ref(), Expr::Symbol(name) if name == variable) {
                Some(right.as_ref().clone())
            } else if matches!(right.as_ref(), Expr::Symbol(name) if name == variable) {
                Some(left.as_ref().clone())
            } else {
                None
            }
        }
        other => Some(other.clone()),
    }
}

/// Certifies that a constant analysis point or value is well-defined and finite on `R`.
pub(super) fn is_well_defined_real_point(point: &Expr) -> bool {
    point.free_symbols().is_empty()
        && super::domain_check::check_domain(&crate::ast::Domain::real(), point, point).is_ok()
        && (super::rat_interval::is_finite_real_const(point, 0)
            || super::exact_eval::constant_expr_value(point).is_some()
            || super::rat_interval::rat_interval(point, 0).is_some())
}

/// Certifies a claimed vertical asymptote `var = point` on at least one side.
pub(super) fn vertical_pole(function: &Expr, var: &SymbolId, expr: &Expr) -> bool {
    let Some(point) = line_value(expr, var) else {
        return false;
    };
    if !is_well_defined_real_point(&point) {
        return false;
    }
    let mut req = BTreeSet::new();
    super::domain_check::collect_required(function, BaseSet::Real, &mut req);
    let rat_pole = rational_pole_at(function, var, &point);
    [true, false].into_iter().any(|side| {
        domain_holds_on_side(&req, var, &point, side)
            && (rat_pole || transcendental_pole_at(function, var, &point, side))
    })
}

fn domain_holds_on_side(
    req: &BTreeSet<Constraint>,
    var: &SymbolId,
    point: &Expr,
    side: bool,
) -> bool {
    req.iter()
        .all(|c| constraint_holds_on_side(c, var, point, side))
}

fn constraint_holds_on_side(
    constraint: &Constraint,
    var: &SymbolId,
    point: &Expr,
    side: bool,
) -> bool {
    match constraint {
        Constraint::Positive(u) => local_side_sign(u, var, point, side) == Some(Ordering::Greater),
        Constraint::NonNegative(u) => {
            local_side_sign(u, var, point, side) == Some(Ordering::Greater)
                || (u.free_symbols().is_empty() && exact_sign(u) == Some(Ordering::Equal))
        }
        Constraint::Negative(u) => local_side_sign(u, var, point, side) == Some(Ordering::Less),
        Constraint::Zero(u) => {
            u.free_symbols().is_empty() && exact_sign(u) == Some(Ordering::Equal)
        }
        Constraint::NonZero(u) => {
            matches!(
                local_side_sign(u, var, point, side),
                Some(Ordering::Greater | Ordering::Less)
            ) || trig_nonzero_on_side(u, var, point, side)
        }
    }
}

fn trig_nonzero_on_side(expr: &Expr, var: &SymbolId, point: &Expr, side: bool) -> bool {
    let Expr::Func(kind @ (FuncKind::Cos | FuncKind::Sin), args) = expr else {
        return false;
    };
    let [arg] = args.as_slice() else {
        return false;
    };
    if trig_zero_at(*kind, arg, var, point) {
        return arg_nonconstant_on_side(arg, var, point, side);
    }
    let arg_at = substitute_expr(arg, var, point);
    if let Some(val) = super::trig_equiv_angles::special_value(*kind, &arg_at)
        && matches!(exact_sign(&val), Some(Ordering::Greater | Ordering::Less))
    {
        return true;
    }
    trig_interval_nonzero(*kind, &arg_at)
}

fn trig_interval_nonzero(kind: FuncKind, arg: &Expr) -> bool {
    let Some((lo, hi)) = super::rat_interval::rat_interval(arg, 0) else {
        return false;
    };
    let Some((pi_lo, pi_hi)) = super::rat_interval::rat_interval(&Expr::Const(MathConst::Pi), 0)
    else {
        return false;
    };
    let (Ok(q_lo), Ok(q_hi)) = (
        lo.checked_div(if lo.is_negative() { &pi_lo } else { &pi_hi }),
        hi.checked_div(if hi.is_negative() { &pi_hi } else { &pi_lo }),
    ) else {
        return false;
    };
    let (s_lo, s_hi) = if kind == FuncKind::Cos {
        let Ok(half) = Rat::from_i64(1).checked_div(&Rat::from_i64(2)) else {
            return false;
        };
        let (Ok(a), Ok(b)) = (q_lo.checked_sub(&half), q_hi.checked_sub(&half)) else {
            return false;
        };
        (a, b)
    } else {
        (q_lo, q_hi)
    };
    if s_lo.is_integer() || s_hi.is_integer() {
        return false;
    }
    let (Ok(f_lo), Ok(f_hi)) = (
        s_lo.numer().checked_div_euclid(&s_lo.denom()),
        s_hi.numer().checked_div_euclid(&s_hi.denom()),
    ) else {
        return false;
    };
    f_lo == f_hi
}

fn arg_nonconstant_on_side(arg: &Expr, var: &SymbolId, point: &Expr, side: bool) -> bool {
    let Ok(deriv) = diff::differentiate(arg, var) else {
        return false;
    };
    matches!(
        local_side_sign(&deriv, var, point, side),
        Some(Ordering::Greater | Ordering::Less)
    )
}

// Cancel common factors before counting poles. When the degrees agree,
// the horizontal line is the ratio of leading coefficients.
pub(super) fn bounded_tails_complete(
    numer: &UniPoly,
    denom: &UniPoly,
    var: &SymbolId,
    lines: &[Asymptote],
) -> Option<bool> {
    let gcd = numer.checked_gcd(denom).ok()?;
    let reduced = denom.checked_div_rem(&gcd).ok()?.0;
    if reduced.degree() == Some(0) {
        return Some(lines.is_empty());
    }
    let limit = if numer.degree() == denom.degree() {
        numer
            .leading_coeff()?
            .checked_div(denom.leading_coeff()?)
            .ok()?
    } else {
        Rat::zero()
    };
    let count = super::sturm::real_root_count(&reduced).ok()?;
    let mut poles = BTreeSet::new();
    let mut horizontal = false;
    for line in lines {
        match line.kind {
            AsymptoteKind::Vertical => {
                let point = line_value(&line.expr, var)?;
                let value = super::exact_eval::constant_expr_value(&point)?;
                if !reduced.eval_surd(&value).ok()?.is_zero() || !poles.insert(value) {
                    return Some(false);
                }
            }
            AsymptoteKind::Horizontal if !horizontal => {
                let y = line_value(&line.expr, &SymbolId::new("y"))?;
                horizontal = super::exact_eval::constant_rational(&y)? == limit;
                if !horizontal {
                    return Some(false);
                }
            }
            _ => return Some(false),
        }
    }
    Some(poles.len() == count && horizontal)
}

pub(super) fn affine_log_arg<'a>(body: &'a Expr, var: &SymbolId) -> Option<&'a Expr> {
    let Expr::Func(FuncKind::Ln | FuncKind::Log10, args) = body else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let (n, d) = rational_eval::univariate_fraction(arg, &Expr::int(0), var)?;
    (n.degree() == Some(1) && d.degree() == Some(0)).then_some(arg)
}

pub(super) fn signed_pole(parts: &super::calc_support::LimitParts, claim: &Expr) -> Option<bool> {
    use crate::ast::LimitDir;
    if let Some(arg) = affine_log_arg(&parts.body, &parts.var) {
        return Some(
            claim.is_neg_infinity()
                && parts.dir != LimitDir::Both
                && valid_log_pole(
                    arg,
                    None,
                    &parts.var,
                    &parts.point,
                    parts.dir == LimitDir::Right,
                ),
        );
    }
    // At a simple rational pole the sign on the right is the sign of N(a)/D′(a).
    let (n, d) = rational_eval::univariate_fraction(&parts.body, &Expr::int(0), &parts.var)?;
    let a = super::exact_eval::constant_rational(&parts.point)?;
    let numerator = n.eval_rat(&a).ok()?;
    let slope = d.derivative().ok()?.eval_rat(&a).ok()?;
    if !d.eval_rat(&a).ok()?.is_zero() || numerator.is_zero() || slope.is_zero() {
        return None;
    }
    let positive = match parts.dir {
        crate::ast::LimitDir::Left => numerator.is_positive() != slope.is_positive(),
        crate::ast::LimitDir::Right => numerator.is_positive() == slope.is_positive(),
        crate::ast::LimitDir::Both => return None,
    };
    Some(if positive {
        claim.is_pos_infinity()
    } else {
        claim.is_neg_infinity()
    })
}

fn rational_pole_at(function: &Expr, var: &SymbolId, point: &Expr) -> bool {
    if let Some((n, d)) = rational_eval::univariate_fraction(function, &Expr::int(0), var)
        && let Some(v) = super::exact_eval::constant_expr_value(point)
        && let Ok(gcd) = n.checked_gcd(&d)
        && let Ok((reduced, _)) = d.checked_div_rem(&gcd)
        && reduced.eval_surd(&v).is_ok_and(|r| r.is_zero())
    {
        return true;
    }
    let at = substitute_expr(function, var, point);
    let Some((numer, denom)) = rational_eval::fraction(&at) else {
        return false;
    };
    matches!(const_quad(&denom), Some(zero) if zero.is_zero())
        && matches!(const_quad(&numer), Some(value) if !value.is_zero())
}

fn const_quad(poly: &eval::Polynomial) -> Option<QuadSurd> {
    if poly.is_empty() {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    }
    if poly.len() != 1 {
        return None;
    }
    let (mon, coeff) = poly.iter().next()?;
    mon.is_empty().then(|| coeff.clone())
}

fn valid_log_pole(
    arg: &Expr,
    base: Option<&Expr>,
    var: &SymbolId,
    point: &Expr,
    side: bool,
) -> bool {
    if !vanishes_at(arg, var, point)
        || local_side_sign(arg, var, point, side) != Some(Ordering::Greater)
    {
        return false;
    }
    base.is_none_or(|b| {
        let b_at = substitute_expr(b, var, point);
        let diff = Expr::add(vec![b_at.clone(), Expr::int(-1)]);
        exact_sign(&b_at) == Some(Ordering::Greater)
            && matches!(exact_sign(&diff), Some(Ordering::Greater | Ordering::Less))
    })
}

fn positive_odd_denom_rat(expr: &Expr) -> bool {
    expr.free_symbols().is_empty()
        && super::exact_eval::constant_rational(expr).is_some_and(|r| {
            r.is_positive()
                && r.denom()
                    .checked_rem_euclid(&crate::num::Int::from_i64(2))
                    .is_ok_and(|rem| !rem.is_zero())
        })
}

fn finite_nonzero_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    matches!(
        exact_sign(&substitute_expr(expr, var, point)),
        Some(Ordering::Greater | Ordering::Less)
    )
}

fn finite_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(expr, var, point);
    exact_sign(&at).is_some() || super::domain_filter_log_ext::rat_interval(&at, 0).is_some()
}

fn transcendental_pole_at(expr: &Expr, var: &SymbolId, point: &Expr, side: bool) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            valid_log_pole(&args[0], None, var, point, side)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            valid_log_pole(&args[0], Some(&args[1]), var, point, side)
        }
        Expr::Func(FuncKind::Tan, args) if args.len() == 1 => {
            trig_zero_at(FuncKind::Cos, &args[0], var, point)
                && arg_nonconstant_on_side(&args[0], var, point, side)
        }
        Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
            trig_zero_at(FuncKind::Sin, &args[0], var, point)
                && arg_nonconstant_on_side(&args[0], var, point, side)
        }
        Expr::Func(FuncKind::Abs | FuncKind::Sinh | FuncKind::Cosh, args) if args.len() == 1 => {
            transcendental_pole_at(&args[0], var, point, side)
        }
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && super::exact_eval::as_int(&args[0])
                    .and_then(crate::num::Int::to_i64)
                    .is_some_and(|d| d >= 3 && d % 2 != 0) =>
        {
            transcendental_pole_at(&args[1], var, point, side)
        }
        Expr::Mul(items) => items.iter().enumerate().any(|(idx, item)| {
            transcendental_pole_at(item, var, point, side)
                && items
                    .iter()
                    .enumerate()
                    .all(|(j, other)| j == idx || finite_nonzero_at(other, var, point))
        }),
        Expr::Add(items) => {
            let mut poles = 0usize;
            for item in items {
                if transcendental_pole_at(item, var, point, side) {
                    poles += 1;
                } else if !finite_at(item, var, point) {
                    return false;
                }
            }
            poles == 1
        }
        Expr::Pow(base, exp) => {
            negative_rat_pole(base, exp, var, point, side)
                || (positive_odd_denom_rat(exp) && transcendental_pole_at(base, var, point, side))
        }
        _ => false,
    }
}

fn negative_rat_pole(base: &Expr, exp: &Expr, var: &SymbolId, point: &Expr, side: bool) -> bool {
    if !exp.free_symbols().is_empty() {
        return false;
    }
    let Some(q) = super::exact_eval::constant_rational(exp) else {
        return false;
    };
    if !q.is_negative() || !vanishes_at(base, var, point) {
        return false;
    }
    let even_denom = q
        .denom()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero());
    match local_side_sign(base, var, point, side) {
        Some(Ordering::Greater) => true,
        Some(Ordering::Less) => !even_denom,
        _ => false,
    }
}

fn vanishes_at(arg: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(arg, var, point);
    eval::constant_value(&at).is_some_and(|value| value.is_zero())
        || exact_sign(&at) == Some(Ordering::Equal)
}

fn trig_zero_at(kind: FuncKind, arg: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(arg, var, point);
    trig_equiv::equivalent(&Expr::func(kind, vec![at]), &Expr::int(0))
}

pub(super) fn local_abs_branch(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = local_abs_branch(&args[0], var, point, right, next)?;
            let sign = local_expr_sign(&inner, var, point, right)?;
            Some(if sign == Ordering::Less {
                Expr::mul(vec![Expr::int(-1), inner])
            } else {
                inner
            })
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Some(reduced) = super::exact_eval_root::sqrt_reduction(args) {
                return local_abs_branch(&reduced, var, point, right, next);
            }
            Some(Expr::func(
                FuncKind::Sqrt,
                vec![local_abs_branch(&args[0], var, point, right, next)?],
            ))
        }
        Expr::Add(items) => items
            .iter()
            .map(|i| local_abs_branch(i, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(items) => items
            .iter()
            .map(|i| local_abs_branch(i, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            local_abs_branch(b, var, point, right, next)?,
            local_abs_branch(e, var, point, right, next)?,
        )),
        Expr::Func(kind, args) => args
            .iter()
            .map(|a| local_abs_branch(a, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(|a| Expr::func(*kind, a)),
        other => Some(other.clone()),
    }
}

fn local_side_sign(expr: &Expr, var: &SymbolId, point: &Expr, right: bool) -> Option<Ordering> {
    let branch = local_abs_branch(expr, var, point, right, 0)?;
    local_expr_sign(&branch, var, point, right)
}

fn contains_abs_or_sign(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs | FuncKind::Sign, _))
        || expr.any_child(contains_abs_or_sign)
}

fn local_expr_sign(expr: &Expr, var: &SymbolId, point: &Expr, right: bool) -> Option<Ordering> {
    let mut current = expr.clone();
    for order in 0..=6usize {
        if contains_abs_or_sign(&current) {
            return None;
        }
        let sign = exact_sign(&substitute_expr(&current, var, point))?;
        if sign != Ordering::Equal {
            return Some(if !right && order % 2 == 1 {
                sign.reverse()
            } else {
                sign
            });
        }
        current = diff::differentiate(&current, var).ok()?;
    }
    None
}
