//! Part C2 extended: `max2`/`min2`
//! parametric equations, and `x_0 in opt_argmin` parameter queries.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, Interval, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::cad::{Query1D, solve_query_1d};
use super::deriv::pick_param;
use super::finalize_param_set;
use super::num::{const_rat, flip_op};
use super::opt::compact_const_endpoints;
use super::parse::{VarDom, collect_math_symbols, func_call_args, parse_binder};
use super::pred::{parse_rat_pred, unwrap_param_wrapper};
use super::subst::{expr_minmax_pair, substitute_expr};

pub(super) fn try_solve_ext(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some((param, ivs)) =
        try_max2_min2_eq(input, opt_target).or_else(|| try_argmin_membership(input, opt_target))
    {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn try_max2_min2_eq(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::Rel(op, l, r) = input else {
        return None;
    };
    if !has_minmax2(input) {
        return None;
    }
    let mut syms = BTreeSet::new();
    collect_math_symbols(input, &mut syms);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if opt_target.is_some_and(|t| t != &param) {
        return None;
    }
    let pred = parse_rat_pred(
        *op,
        &rewrite_minmax2_to_abs(l),
        &rewrite_minmax2_to_abs(r),
        &SymbolId::new("__mm"),
        &param,
    )?;
    let q = Query1D::ForAll {
        dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred,
    };
    Some((param, solve_query_1d(&VarDom::all_reals(), &q)?))
}

fn has_minmax2(expr: &Expr) -> bool {
    func_call_args(expr, "max2", 2).is_some()
        || func_call_args(expr, "min2", 2).is_some()
        || expr.any_child(has_minmax2)
}

fn rewrite_minmax2_to_abs(expr: &Expr) -> Expr {
    if let Some([a, b]) = func_call_args(expr, "max2", 2) {
        return expr_minmax_pair(rewrite_minmax2_to_abs(a), rewrite_minmax2_to_abs(b), false);
    }
    if let Some([a, b]) = func_call_args(expr, "min2", 2) {
        return expr_minmax_pair(rewrite_minmax2_to_abs(a), rewrite_minmax2_to_abs(b), true);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(rewrite_minmax2_to_abs).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(rewrite_minmax2_to_abs).collect()),
        Expr::Pow(a, b) => Expr::pow(rewrite_minmax2_to_abs(a), rewrite_minmax2_to_abs(b)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(rewrite_minmax2_to_abs).collect()),
        _ => expr.clone(),
    }
}

fn try_argmin_membership(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (wrapped, core) = unwrap_param_wrapper(input);
    let (explicit_p, param_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VarDom::all_reals()),
    };
    let [x0_e, argmin_e] = func_call_args(core, "set_in", 2)? else {
        return None;
    };
    let (is_min, args) = match (
        func_call_args(argmin_e, "opt_argmin", 2),
        func_call_args(argmin_e, "opt_argmax", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let [xb, body] = args else { return None };
    let (x, x_dom) = parse_binder(xb, explicit_p.as_ref())?;
    let param = pick_param(body, &x, explicit_p.as_ref(), opt_target)?;
    let diff = Expr::add(vec![
        body.clone(),
        Expr::mul(vec![Expr::int(-1), substitute_expr(body, &x, x0_e)]),
    ]);
    let op = if is_min { RelOp::Ge } else { RelOp::Le };
    let pred = argmin_diff_pred(&diff, op, x0_e, &x, &x_dom, &param)?;
    Some((
        param,
        solve_query_1d(&param_dom, &Query1D::ForAll { dom: x_dom, pred })?,
    ))
}

fn argmin_diff_pred(
    diff: &Expr,
    op: RelOp,
    x0_e: &Expr,
    x: &SymbolId,
    x_dom: &VarDom,
    param: &SymbolId,
) -> Option<super::cad::Pred1D> {
    let mp = MultiPoly::from_expr(diff).ok()??;
    if mp.degree_in(x) <= 2 {
        return parse_rat_pred(op, diff, &Expr::int(0), x, param);
    }
    if mp.degree_in(x) != 3 {
        return None;
    }
    let x0_r = const_rat(x0_e)?;
    let fac = MultiPoly::var(x.clone())
        .checked_sub(&MultiPoly::constant(x0_r.clone()))
        .ok()?;
    let quot = mp.exact_div_by(&fac).ok()??;
    let (lo, hi) = compact_const_endpoints(x_dom)?;
    let q_op = if x0_r == hi {
        flip_op(op)
    } else if x0_r == lo {
        op
    } else {
        return None;
    };
    parse_rat_pred(q_op, &quot.to_expr(), &Expr::int(0), x, param)
}
