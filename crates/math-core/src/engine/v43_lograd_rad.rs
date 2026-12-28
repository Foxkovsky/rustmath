//! Core radical equation and inequality solver for `v43_lograd`:
//! direct `sqrt`/`root` comparison and checked real-line partition for
//! substituted or nested radical subproblems.
#![forbid(unsafe_code)]

use crate::ast::{Endpoint, Expr, FuncKind, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;

use super::dom::{RawSet, Span, build_cells_from_crits, crit_from_expr, eval_const_f64};
use super::log::collect_endpoints;
use super::poly::int_from_expr;
use super::solve_sub;

pub(super) fn has_var_rad(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0].free_symbols().contains(var) => true,
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1].free_symbols().contains(var) => true,
        Expr::Pow(b, e)
            if b.free_symbols().contains(var) && as_rat(e).is_some_and(|r| !r.is_integer()) =>
        {
            true
        }
        _ => expr.any_child(|c| has_var_rad(c, var)),
    }
}

/// Attempts radical solving routes on a 1-variable relation.
pub(super) fn try_solve_rad(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if !has_var_rad(left, var) && !has_var_rad(right, var) {
        return None;
    }
    let (rule, method) = if op == RelOp::Eq {
        (
            "ineq_find_critical_points",
            MethodId::RadicalEqIsolateSquare,
        )
    } else {
        ("ineq_radical_domain", MethodId::InequalityTranscendental)
    };
    if let Some(set) = try_direct_root_cmp(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_real_order_raw_set(op, left, right, var) {
        return Some((set, rule, method));
    }
    None
}

fn try_direct_root_cmp(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (n, a, rhs, cur_op) = if let Some((n, a)) = unwrap_root_node(left, var) {
        (n, a, right, op)
    } else if let Some((n, a)) = unwrap_root_node(right, var) {
        (n, a, left, op.converse())
    } else {
        return None;
    };
    let b_pow = if let Some((n2, b)) = unwrap_root_node(rhs, var)
        && n2 == n
    {
        b
    } else if !rhs.free_symbols().contains(var) {
        if n % 2 == 0 && eval_const_f64(rhs)? < 0.0 {
            return build_cells_from_crits(raw_input, op, left, right, var, Vec::new());
        }
        canon(&Expr::pow(rhs.clone(), Expr::int(n))).ok()?
    } else {
        return None;
    };
    let (sub, _, _) = solve_sub(raw_input, cur_op, &a, &b_pow, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn unwrap_root_node(expr: &Expr, var: &SymbolId) -> Option<(i64, Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0].free_symbols().contains(var) => {
            Some((2, a[0].clone()))
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 && a[1].free_symbols().contains(var) => {
            let n = int_from_expr(&a[0]).filter(|&v| (2..=6).contains(&v))?;
            Some((n, a[1].clone()))
        }
        _ => None,
    }
}

fn try_real_order_raw_set(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<RawSet> {
    let rel = Expr::rel(op, left.clone(), right.clone());
    let p = super::super::ineq_real::partition(&rel, var)?;
    let mut spans = Vec::with_capacity(p.intervals.len());
    for iv in p.intervals {
        let lo = match iv.lower().endpoint() {
            Endpoint::NegInf => None,
            Endpoint::PosInf => return None,
            Endpoint::Finite(e) => Some((crit_from_expr(e.clone())?, iv.lower().is_inclusive())),
        };
        let hi = match iv.upper().endpoint() {
            Endpoint::PosInf => None,
            Endpoint::NegInf => return None,
            Endpoint::Finite(e) => Some((crit_from_expr(e.clone())?, iv.upper().is_inclusive())),
        };
        spans.push(Span { lo, hi });
    }
    RawSet::coalesce(spans)
}
