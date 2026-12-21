#![forbid(unsafe_code)]
//! Independent TCB Leibniz integral differentiation rule for `verify::diff`.

use std::collections::BTreeSet;

use crate::ast::{
    BaseSet, Constraint, Domain, Expr, FuncKind, MAX_EXPR_DEPTH, MathConst, SymbolId, Unsupported,
};

use super::diff::{add, diff, is_zero, mul, spend};

/// Differentiates `∫_{lo}^{hi} body d(dummy)` with respect to `var`.
///
/// Fails closed unless `body`, `lo`, `hi` are smooth real elementary expressions,
/// `body` has no free `var` (when `dummy != var`), and every intrinsic domain guard
/// of `body` involving `dummy` holds identically on `R`.
pub(super) fn leibniz_rule(
    body: &Expr,
    dummy: &SymbolId,
    lo: &Expr,
    hi: &Expr,
    var: &SymbolId,
    depth: usize,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    if !leibniz_supported(body, dummy, lo, hi, var) {
        return Err(Unsupported::OutOfScope("differentiation_not_supported"));
    }
    let d_hi = diff(hi, var, depth, budget)?;
    let d_lo = diff(lo, var, depth, budget)?;
    let mut terms = Vec::new();
    if !is_zero(&d_hi) {
        let f_hi = subst_bound(body, dummy, hi, hi.node_count(), hi.depth(), depth, budget)?;
        terms.push(mul(vec![f_hi, d_hi]));
    }
    if !is_zero(&d_lo) {
        let f_lo = subst_bound(body, dummy, lo, lo.node_count(), lo.depth(), depth, budget)?;
        terms.push(mul(vec![Expr::int(-1), f_lo, d_lo]));
    }
    Ok(add(terms))
}

/// Check the integral before substitution can erase an undefined bound or integrand.
pub(crate) fn leibniz_supported(
    body: &Expr,
    dummy: &SymbolId,
    lo: &Expr,
    hi: &Expr,
    var: &SymbolId,
) -> bool {
    if dummy != var && body.free_symbols().contains(var) {
        return false;
    }
    let real = Domain::real();
    let body_domain = leibniz_body_domain(dummy, lo, hi, &real);
    for expr in [body, lo, hi] {
        if !is_smooth_leibniz_expr(expr, 0) {
            return false;
        }
        let mut required = BTreeSet::new();
        super::domain_check::collect_required(expr, BaseSet::Real, &mut required);
        required.retain(|c| {
            let symbols = constraint_expr(c).free_symbols();
            if expr == body
                && matches!(c, Constraint::NonZero(Expr::Symbol(s)) if s == dummy)
                && has_removable_zero_sinc(body, dummy)
            {
                return false;
            }
            symbols.is_empty() || (expr == body && symbols.contains(dummy))
        });
        let check_dom = if expr == body { &body_domain } else { &real };
        if super::domain_check_imply::covers_set(check_dom, &required).is_err() {
            return false;
        }
    }
    true
}

fn leibniz_body_domain(dummy: &SymbolId, lo: &Expr, hi: &Expr, real: &Domain) -> Domain {
    let mut dom = real.clone();
    let pos_bounds = BTreeSet::from([
        Constraint::Positive(lo.clone()),
        Constraint::Positive(hi.clone()),
    ]);
    if super::domain_check_imply::covers_set(real, &pos_bounds).is_ok() {
        dom.constraints
            .insert(Constraint::Positive(Expr::Symbol(dummy.clone())));
        return dom;
    }
    let nonneg_bounds = BTreeSet::from([
        Constraint::NonNegative(lo.clone()),
        Constraint::NonNegative(hi.clone()),
    ]);
    if super::domain_check_imply::covers_set(real, &nonneg_bounds).is_ok() {
        dom.constraints
            .insert(Constraint::NonNegative(Expr::Symbol(dummy.clone())));
    }
    dom
}

fn constraint_expr(c: &Constraint) -> &Expr {
    match c {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    }
}

/// True when `body` is `c * sin(k * dummy) / dummy` (removable singularity at `dummy = 0`).
fn has_removable_zero_sinc(body: &Expr, dummy: &SymbolId) -> bool {
    let Expr::Mul(items) = body else {
        return false;
    };
    let (mut saw_inv, mut saw_sin) = (false, false);
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(base.as_ref(), Expr::Symbol(s) if s == dummy)
            && super::exact_eval::constant_rational(exp) == Some(crate::num::Rat::from_i64(-1))
        {
            if saw_inv {
                return false;
            }
            saw_inv = true;
        } else if let Expr::Func(FuncKind::Sin, args) = item
            && let [arg] = args.as_slice()
            && is_linear_zero_multiple(arg, dummy)
        {
            saw_sin = true;
        } else if item.free_symbols().contains(dummy) {
            return false;
        }
    }
    saw_inv && saw_sin
}

fn is_linear_zero_multiple(expr: &Expr, dummy: &SymbolId) -> bool {
    match expr {
        Expr::Symbol(s) => s == dummy,
        Expr::Mul(items) => {
            let mut saw_var = false;
            for item in items {
                if matches!(item, Expr::Symbol(s) if s == dummy) {
                    if saw_var {
                        return false;
                    }
                    saw_var = true;
                } else if item.free_symbols().contains(dummy) {
                    return false;
                }
            }
            saw_var
        }
        _ => false,
    }
}

fn subst_list(
    items: &[Expr],
    target: &SymbolId,
    replacement: &Expr,
    rep: (usize, usize),
    depth: usize,
    budget: &mut usize,
) -> Result<Vec<Expr>, Unsupported> {
    items
        .iter()
        .map(|i| subst_bound(i, target, replacement, rep.0, rep.1, depth, budget))
        .collect()
}

fn subst_bound(
    expr: &Expr,
    target: &SymbolId,
    replacement: &Expr,
    rep_nodes: usize,
    rep_depth: usize,
    depth: usize,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    if depth > MAX_EXPR_DEPTH {
        return Err(Unsupported::OutOfScope("diff_depth_budget"));
    }
    let next = depth + 1;
    let rep = (rep_nodes, rep_depth);
    match expr {
        Expr::Symbol(s) if s == target => {
            if depth.saturating_add(rep_depth) > MAX_EXPR_DEPTH {
                return Err(Unsupported::OutOfScope("diff_depth_budget"));
            }
            spend(budget, rep_nodes.max(1))?;
            Ok(replacement.clone())
        }
        Expr::Add(items) => {
            spend(budget, 1)?;
            Ok(Expr::add(subst_list(
                items,
                target,
                replacement,
                rep,
                next,
                budget,
            )?))
        }
        Expr::Mul(items) => {
            spend(budget, 1)?;
            Ok(Expr::mul(subst_list(
                items,
                target,
                replacement,
                rep,
                next,
                budget,
            )?))
        }
        Expr::Pow(b, e) => {
            spend(budget, 1)?;
            Ok(Expr::pow(
                subst_bound(b, target, replacement, rep_nodes, rep_depth, next, budget)?,
                subst_bound(e, target, replacement, rep_nodes, rep_depth, next, budget)?,
            ))
        }
        Expr::Func(k, args) => {
            spend(budget, 1)?;
            Ok(Expr::func(
                *k,
                subst_list(args, target, replacement, rep, next, budget)?,
            ))
        }
        other => {
            spend(budget, 1)?;
            Ok(other.clone())
        }
    }
}

fn is_smooth_leibniz_expr(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_EXPR_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Symbol(_)
        | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_smooth_leibniz_expr(i, next))
        }
        Expr::Pow(b, e) => is_smooth_leibniz_expr(b, next) && is_smooth_leibniz_expr(e, next),
        Expr::Func(FuncKind::Root, args) => {
            matches!(args.as_slice(), [degree, radicand]
                if super::exact_eval::constant_rational(degree)
                    .is_some_and(|r| r.is_integer() && r.numer().to_i64().is_some_and(|k| k >= 2))
                && is_smooth_leibniz_expr(degree, next)
                && is_smooth_leibniz_expr(radicand, next))
        }
        Expr::Func(kind, args) => {
            let arity = if *kind == FuncKind::Log { 2 } else { 1 };
            args.len() == arity
                && matches!(
                    kind,
                    FuncKind::Sin
                        | FuncKind::Cos
                        | FuncKind::Tan
                        | FuncKind::Cot
                        | FuncKind::Sec
                        | FuncKind::Csc
                        | FuncKind::Asin
                        | FuncKind::Acos
                        | FuncKind::Atan
                        | FuncKind::Acot
                        | FuncKind::Asec
                        | FuncKind::Acsc
                        | FuncKind::Sinh
                        | FuncKind::Cosh
                        | FuncKind::Tanh
                        | FuncKind::Coth
                        | FuncKind::Sech
                        | FuncKind::Csch
                        | FuncKind::Asinh
                        | FuncKind::Acosh
                        | FuncKind::Atanh
                        | FuncKind::Acoth
                        | FuncKind::Asech
                        | FuncKind::Acsch
                        | FuncKind::Ln
                        | FuncKind::Log10
                        | FuncKind::Log
                        | FuncKind::Sqrt
                )
                && args.iter().all(|a| is_smooth_leibniz_expr(a, next))
        }
        _ => false,
    }
}
