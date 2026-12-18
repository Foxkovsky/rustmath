#![forbid(unsafe_code)]
//! Symbolic point evaluation, definedness checks, and guard collection for `limits_param`.

use std::collections::BTreeSet;

use crate::ast::{Constraint, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::Int;

use super::limits_helpers;
use super::m3_trig_angles;

const MAX_FOLD_DEPTH: usize = 48;

pub(super) fn eval_sym_at(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let sub = limits_helpers::substitute(expr, var, point);
    let Some(folded) = fold_eval(&sub, 0)? else {
        return Ok(None);
    };
    let canonical = canon(&folded)?;
    Ok(is_defined_sym(&canonical, 0).then_some(canonical))
}

fn fold_eval(expr: &Expr, depth: usize) -> Result<Option<Expr>, Unsupported> {
    if depth > MAX_FOLD_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => {
            let mut mapped = Vec::with_capacity(items.len());
            for i in items {
                let Some(v) = fold_eval(i, next)? else {
                    return Ok(None);
                };
                mapped.push(v);
            }
            canon(&Expr::add(mapped)).map(Some)
        }
        Expr::Mul(items) => {
            let mut mapped = Vec::with_capacity(items.len());
            for i in items {
                let Some(v) = fold_eval(i, next)? else {
                    return Ok(None);
                };
                mapped.push(v);
            }
            if mapped.iter().any(is_literal_zero) {
                return Ok(Some(Expr::int(0)));
            }
            canon(&Expr::mul(mapped)).map(Some)
        }
        Expr::Pow(base, exp) => fold_pow(base, exp, next),
        Expr::Func(kind, args) => fold_func(*kind, args, next),
        _ => Ok(is_defined_sym(expr, depth).then(|| expr.clone())),
    }
}

fn fold_pow(base: &Expr, exp: &Expr, depth: usize) -> Result<Option<Expr>, Unsupported> {
    let (Some(b), Some(e)) = (fold_eval(base, depth)?, fold_eval(exp, depth)?) else {
        return Ok(None);
    };
    let raw = Expr::pow(b.clone(), e.clone());
    if !is_defined_sym(&raw, depth) {
        return Ok(None);
    }
    if as_rat(&b).is_some_and(|r| r.is_one()) {
        return Ok(Some(Expr::int(1)));
    }
    if is_literal_zero(&e) && !is_literal_zero(&b) {
        return Ok(Some(Expr::int(1)));
    }
    if as_rat(&e).is_some_and(|r| r.is_one()) {
        return Ok(Some(b));
    }
    canon(&raw).map(Some)
}

fn fold_func(kind: FuncKind, args: &[Expr], depth: usize) -> Result<Option<Expr>, Unsupported> {
    let mut mapped = Vec::with_capacity(args.len());
    for a in args {
        let Some(v) = fold_eval(a, depth)? else {
            return Ok(None);
        };
        mapped.push(v);
    }
    if let [arg] = mapped.as_slice() {
        if let Some(val) = fold_trig_val(kind, arg)? {
            return Ok(Some(val));
        }
        if kind == FuncKind::Ln && as_rat(arg).is_some_and(|r| r.is_one()) {
            return Ok(Some(Expr::int(0)));
        }
    }
    let built = Expr::func(kind, mapped);
    if !is_defined_sym(&built, depth) {
        return Ok(None);
    }
    canon(&built).map(Some)
}

fn fold_trig_val(kind: FuncKind, arg: &Expr) -> Result<Option<Expr>, Unsupported> {
    if is_literal_zero(arg) {
        return Ok(match kind {
            FuncKind::Sin | FuncKind::Tan => Some(Expr::int(0)),
            FuncKind::Cos | FuncKind::Sec => Some(Expr::int(1)),
            _ => None,
        });
    }
    let Some(r) = m3_trig_angles::pi_rat(arg) else {
        return Ok(None);
    };
    match kind {
        FuncKind::Sin | FuncKind::Cos => {
            let Some(val) = m3_trig_angles::special_sin_cos_val(kind, &r) else {
                return Ok(None);
            };
            canon(&val).map(Some)
        }
        FuncKind::Tan => {
            let Some(val) = m3_trig_angles::special_tan_val(&r) else {
                return Ok(None);
            };
            canon(&val).map(Some)
        }
        FuncKind::Sec => {
            let Some(c) = m3_trig_angles::special_sin_cos_val(FuncKind::Cos, &r) else {
                return Ok(None);
            };
            let c = canon(&c)?;
            if is_literal_zero(&c) {
                return Ok(None);
            }
            canon(&Expr::pow(c, Expr::int(-1))).map(Some)
        }
        _ => Ok(None),
    }
}

pub(super) fn is_zero_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    eval_sym_at(expr, var, point)
        .ok()
        .flatten()
        .is_some_and(|v| is_sym_zero(&v))
}

pub(super) fn is_sym_zero(expr: &Expr) -> bool {
    is_literal_zero(expr) || canon_expand(expr).is_ok_and(|expanded| is_literal_zero(&expanded))
}

pub(super) fn is_literal_zero(expr: &Expr) -> bool {
    as_rat(expr).is_some_and(|r| r.is_zero())
}

pub(super) fn collect_exp_base_guards(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    out: &mut Vec<Constraint>,
    depth: usize,
) {
    if depth > MAX_FOLD_DEPTH {
        return;
    }
    match expr {
        Expr::Pow(base, exp) => {
            if (exp.free_symbols().contains(var) || !exp.free_symbols().is_empty())
                && let Ok(Some(b_at)) = eval_sym_at(base, var, point)
                && !b_at.free_symbols().is_empty()
                && !b_at.free_symbols().contains(var)
            {
                out.push(Constraint::positive(b_at));
            }
            collect_exp_base_guards(base, var, point, out, depth + 1);
            collect_exp_base_guards(exp, var, point, out, depth + 1);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_exp_base_guards(item, var, point, out, depth + 1);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_expr_guards(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<Constraint>,
    depth: usize,
) {
    if depth > MAX_FOLD_DEPTH || expr.free_symbols().contains(var) {
        return;
    }
    match expr {
        Expr::Pow(base, exp) => {
            if as_rat(exp).is_some_and(|r| r.is_negative()) {
                collect_nonzero_guards(base, var, out, depth + 1);
            }
            collect_expr_guards(base, var, out, depth + 1);
            collect_expr_guards(exp, var, out, depth + 1);
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) if args.len() == 1 => {
            if !args[0].free_symbols().is_empty() {
                out.push(Constraint::positive(args[0].clone()));
            }
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            for item in items {
                collect_expr_guards(item, var, out, depth + 1);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_nonzero_guards(
    expr: &Expr,
    var: &SymbolId,
    out: &mut Vec<Constraint>,
    depth: usize,
) {
    if depth > MAX_FOLD_DEPTH || expr.free_symbols().is_empty() || expr.free_symbols().contains(var)
    {
        return;
    }
    match expr {
        Expr::Mul(items) => {
            for item in items {
                collect_nonzero_guards(item, var, out, depth + 1);
            }
        }
        Expr::Pow(base, _) => collect_nonzero_guards(base, var, out, depth + 1),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            out.push(Constraint::positive(args[0].clone()))
        }
        _ => out.push(Constraint::non_zero(expr.clone())),
    }
}

pub(super) fn dedup_guards(guards: Vec<Constraint>) -> Vec<Constraint> {
    let mut seen = BTreeSet::new();
    guards
        .into_iter()
        .filter(|g| seen.insert(g.clone()))
        .collect()
}

pub(super) fn is_defined_sym(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_FOLD_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Const(MathConst::Infinity | MathConst::I) => false,
        Expr::Pow(base, exp) => {
            if !is_defined_sym(base, next) || !is_defined_sym(exp, next) {
                return false;
            }
            if let Some(r) = as_rat(exp) {
                if (r.is_negative() || r.is_zero()) && is_literal_zero(base) {
                    return false;
                }
                if r.denom()
                    .checked_rem_euclid(&Int::from_i64(2))
                    .is_ok_and(|rem| rem.is_zero())
                    && as_rat(base).is_some_and(|v| v.is_negative())
                {
                    return false;
                }
            } else if as_rat(base).is_some_and(|v| !v.is_positive()) {
                return false;
            }
            true
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10, args) => {
            args.len() == 1
                && !as_rat(&args[0]).is_some_and(|v| !v.is_positive())
                && is_defined_sym(&args[0], next)
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            args.len() == 1
                && !as_rat(&args[0]).is_some_and(|v| v.is_negative())
                && is_defined_sym(&args[0], next)
        }
        Expr::Func(FuncKind::Tan | FuncKind::Sec, args) => {
            args.len() == 1
                && is_defined_sym(&args[0], next)
                && m3_trig_angles::pi_rat(&args[0]).is_none_or(|r| {
                    m3_trig_angles::special_sin_cos_val(FuncKind::Cos, &r)
                        .and_then(|c| canon(&c).ok())
                        .is_none_or(|c| !is_literal_zero(&c))
                })
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().all(|i| is_defined_sym(i, next))
        }
        _ => true,
    }
}

pub(super) fn contains_nonsmooth(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_FOLD_DEPTH {
        return true;
    }
    matches!(expr, Expr::Func(FuncKind::Abs | FuncKind::Sign, _))
        || expr.any_child(|c| contains_nonsmooth(c, depth + 1))
}
