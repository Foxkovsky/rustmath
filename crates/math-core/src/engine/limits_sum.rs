//! Sequence limits containing finite symbolic sums (`lim_{n->inf} f(sum_{k=a}^{n+s} g(k))`).
//!
//! Evaluates each inner finite sum via `series_sym_closed` / `series::poly_closed`,
//! emits a verified `LimitAlgebraic` rewrite step witnessing the closed forms, and
//! delegates the resulting closed-form limit to the standard limit solver.
#![forbid(unsafe_code)]

use crate::ast::{Expr, LimitStepKind, Obligation, StepKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::limits_helpers::{LimitData, substitute};
use super::series::poly_closed;
use super::series_sym_closed::symbolic_closed;

/// True when `expr` contains any `Expr::Sum` node.
pub(super) fn contains_sum(expr: &Expr) -> bool {
    matches!(expr, Expr::Sum { .. }) || expr.any_child(contains_sum)
}

/// Evaluates finite sums inside a limit at `+infinity` and solves the resulting limit.
pub(super) fn solve_sum_limit(
    _current: &Expr,
    data: &LimitData,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !data.point.is_pos_infinity() || !contains_sum(&data.body) {
        return Ok(None);
    }
    let mut witnesses = Vec::new();
    let Some(replaced) = rewrite_sums(&data.body, &data.var, &mut witnesses) else {
        return Ok(None);
    };
    if witnesses.is_empty() || contains_sum(&replaced) {
        return Ok(None);
    }
    let next_body = super::limits_helpers::flatten_powers(&replaced);
    let next_limit = Expr::limit(
        next_body,
        Some(data.var.clone()),
        data.point.clone(),
        data.dir,
    );
    let mut inner: Option<KernelOutcome> = None;
    for strategy in [
        "limit_direct",
        "limit_algebraic",
        "limit_lhopital",
        "limit_taylor",
    ] {
        if let Some(found) = super::limits::solve(strategy, &next_limit, Some(&data.var))? {
            inner = Some(found);
            break;
        }
    }
    let Some(inner) = inner else {
        return Ok(None);
    };
    let step0 = KernelStep {
        after: next_limit,
        obligation: Obligation::LimitStep {
            kind: LimitStepKind::Algebraic,
        },
        args: witnesses,
        kind: StepKind::Transform,
        rule: Some("limit_substitute"),
        detail: None,
        substeps: Vec::new(),
    };
    let mut extra_steps = Vec::with_capacity(1 + inner.extra_steps.len());
    extra_steps.push((None, inner.step));
    extra_steps.extend(inner.extra_steps);
    Ok(Some(KernelOutcome {
        step: step0,
        answer: inner.answer,
        guards: inner.guards,
        extra_steps,
    }))
}

fn rewrite_sums(expr: &Expr, limit_var: &SymbolId, witnesses: &mut Vec<Expr>) -> Option<Expr> {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            if witnesses.len() >= 4 {
                return None;
            }
            let closed = eval_sum_closed(body, var, lower, upper, limit_var)?;
            witnesses.push(closed.clone());
            Some(closed)
        }
        Expr::Add(items) => items
            .iter()
            .map(|i| rewrite_sums(i, limit_var, witnesses))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(items) => items
            .iter()
            .map(|i| rewrite_sums(i, limit_var, witnesses))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            rewrite_sums(b, limit_var, witnesses)?,
            rewrite_sums(e, limit_var, witnesses)?,
        )),
        Expr::Func(k, args) => args
            .iter()
            .map(|a| rewrite_sums(a, limit_var, witnesses))
            .collect::<Option<Vec<_>>>()
            .map(|v| Expr::func(*k, v)),
        other => Some(other.clone()),
    }
}

fn eval_sum_closed(
    body: &Expr,
    index: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    limit_var: &SymbolId,
) -> Option<Expr> {
    let lower_i64 = as_rat(lower)
        .filter(|r| r.is_integer())
        .and_then(|r| r.numer().to_i64())?;
    let shift = upper_shift(upper, limit_var)?;
    if !(-2..=2).contains(&shift) {
        return None;
    }
    if index == limit_var || body.free_symbols().contains(limit_var) {
        return None;
    }
    let fresh = SymbolId::new("__sum_lim_u");
    let body_c = canon(body).ok()?;
    let raw = poly_closed(&body_c, index, &fresh, lower_i64)
        .or_else(|| symbolic_closed(&body_c, index, &fresh, lower_i64))?;
    let substituted = substitute(&raw, &fresh, upper);
    crate::canon::canon_expand(&substituted)
        .or_else(|_| canon(&substituted))
        .ok()
}

fn upper_shift(upper: &Expr, limit_var: &SymbolId) -> Option<i64> {
    let poly = UniPoly::from_expr(upper, limit_var).ok()??;
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() || !poly.coeff(0).is_integer() {
        return None;
    }
    poly.coeff(0).numer().to_i64()
}
