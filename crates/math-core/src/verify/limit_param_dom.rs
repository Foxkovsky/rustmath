#![forbid(unsafe_code)]
//! Fail-closed real-domain definedness, sign, and one-sided radical checks for `verify::limit_*`.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, LimitDir, MathConst, SymbolId};

use super::domain_check_imply::covers_set;
use super::{diff, domain_check, eval, exact_eval, m4_support, trig_equiv_angles};

pub(super) const MAX_SIMPLIFY_DEPTH: usize = 48;

/// Positive whitelist for real-analysis limit verifiers (never leaks into Complex).
pub(crate) fn is_real_domain(dom: &Domain) -> bool {
    matches!(dom.base_set, BaseSet::Real | BaseSet::Integer)
}

/// Evaluates `expr` at `var = point` ONLY when every subexpression is provably defined.
pub(super) fn eval_defined_at_point(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dom: &Domain,
) -> Option<Expr> {
    let sub = domain_check::substitute_expr(expr, var, point);
    simplify_defined_point_expr(&sub, dom, 0)
}

/// Simplifies a substituted point expression without ever collapsing undefined subterms.
pub(super) fn simplify_defined_point_expr(expr: &Expr, dom: &Domain, depth: usize) -> Option<Expr> {
    if depth > MAX_SIMPLIFY_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Const(MathConst::Infinity | MathConst::I) => None,
        Expr::Add(items) => {
            let mapped = items
                .iter()
                .map(|e| simplify_defined_point_expr(e, dom, next))
                .collect::<Option<Vec<_>>>()?;
            let terms: Vec<_> = mapped
                .into_iter()
                .filter(|v| !is_exact_zero_literal(v))
                .collect();
            Some(match terms.as_slice() {
                [] => Expr::int(0),
                [only] => only.clone(),
                _ => Expr::add(terms),
            })
        }
        Expr::Mul(items) => {
            let mapped = items
                .iter()
                .map(|e| simplify_defined_point_expr(e, dom, next))
                .collect::<Option<Vec<_>>>()?;
            if mapped.iter().any(is_exact_zero_literal) {
                return Some(Expr::int(0));
            }
            Some(Expr::mul(mapped))
        }
        Expr::Pow(base, exp) => simplify_defined_pow(base, exp, dom, next),
        Expr::Func(kind, args) => simplify_defined_func(*kind, args, dom, next),
        _ => is_defined_at_point(expr, dom, depth).then(|| expr.clone()),
    }
}

fn simplify_defined_pow(base: &Expr, exp: &Expr, dom: &Domain, depth: usize) -> Option<Expr> {
    let b = simplify_defined_point_expr(base, dom, depth)?;
    let e = simplify_defined_point_expr(exp, dom, depth)?;
    let raw = Expr::pow(b.clone(), e.clone());
    if !is_defined_at_point(&raw, dom, depth) {
        return None;
    }
    if is_exact_one_literal(&b) {
        return Some(Expr::int(1));
    }
    if is_exact_zero_literal(&e) && proven_nonzero(&b, dom, 0) {
        return Some(Expr::int(1));
    }
    if is_exact_one_literal(&e) {
        return Some(b);
    }
    Some(raw)
}

fn simplify_defined_func(
    kind: FuncKind,
    args: &[Expr],
    dom: &Domain,
    depth: usize,
) -> Option<Expr> {
    let mapped = args
        .iter()
        .map(|e| simplify_defined_point_expr(e, dom, depth))
        .collect::<Option<Vec<_>>>()?;
    if !func_defined(kind, &mapped, dom, depth) {
        return None;
    }
    if let [arg] = mapped.as_slice() {
        if let Some(val) = fold_exact_trig(kind, arg) {
            return Some(val);
        }
        if kind == FuncKind::Ln && is_exact_one_literal(arg) {
            return Some(Expr::int(0));
        }
    }
    Some(Expr::func(kind, mapped))
}

/// Fail-closed check that `expr` is well-defined in `R` under `dom` (no poles,
/// negative even roots, invalid logs, unguarded symbolic trig poles, or `0^(-k)`).
pub(crate) fn is_defined_at_point(expr: &Expr, dom: &Domain, depth: usize) -> bool {
    if depth > MAX_SIMPLIFY_DEPTH || !is_real_domain(dom) {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Const(MathConst::E | MathConst::Pi) => true,
        Expr::Const(MathConst::Infinity | MathConst::I) => false,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|e| is_defined_at_point(e, dom, next))
        }
        Expr::Pow(base, exp) => pow_defined(base, exp, dom, next),
        Expr::Func(kind, args) => func_defined(*kind, args, dom, next),
        _ => false,
    }
}

fn pow_defined(base: &Expr, exp: &Expr, dom: &Domain, depth: usize) -> bool {
    if !is_defined_at_point(base, dom, depth) || !is_defined_at_point(exp, dom, depth) {
        return false;
    }
    let Some(r) = exact_eval::constant_rational(exp) else {
        return proven_positive(base, dom, 0);
    };
    if (r.is_negative() || r.is_zero()) && !proven_nonzero(base, dom, 0) {
        return false;
    }
    if r.denom()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero())
        && !proven_positive(base, dom, 0)
        && !is_exact_zero_literal(base)
    {
        return false;
    }
    true
}

fn func_defined(kind: FuncKind, args: &[Expr], dom: &Domain, depth: usize) -> bool {
    if !args.iter().all(|a| is_defined_at_point(a, dom, depth)) {
        return false;
    }
    match kind {
        FuncKind::Sin
        | FuncKind::Cos
        | FuncKind::Sinh
        | FuncKind::Cosh
        | FuncKind::Tanh
        | FuncKind::Sech
        | FuncKind::Atan
        | FuncKind::Acot
        | FuncKind::Asinh => args.len() == 1,
        FuncKind::Ln | FuncKind::Log10 => args.len() == 1 && proven_positive(&args[0], dom, 0),
        FuncKind::Log => {
            args.len() == 2
                && proven_positive(&args[0], dom, 0)
                && proven_positive(&args[1], dom, 0)
                && !is_exact_one_literal(&args[1])
                && proven_nonzero(&Expr::add(vec![args[1].clone(), Expr::int(-1)]), dom, 0)
        }
        FuncKind::Sqrt => {
            args.len() == 1
                && (proven_positive(&args[0], dom, 0) || is_exact_zero_literal(&args[0]))
        }
        FuncKind::Root if args.len() == 2 => {
            let Some(deg) = exact_eval::constant_rational(&args[0]) else {
                return false;
            };
            let Some(k) = deg.is_integer().then(|| deg.numer().to_i64()).flatten() else {
                return false;
            };
            if k < 2 {
                return false;
            }
            if k % 2 == 0 {
                proven_positive(&args[1], dom, 0) || is_exact_zero_literal(&args[1])
            } else {
                true
            }
        }
        FuncKind::Tan | FuncKind::Sec if args.len() == 1 => {
            trig_denom_nonzero(FuncKind::Cos, &args[0], dom)
        }
        FuncKind::Cot | FuncKind::Csc if args.len() == 1 => {
            trig_denom_nonzero(FuncKind::Sin, &args[0], dom)
        }
        FuncKind::Coth | FuncKind::Csch => args.len() == 1 && proven_nonzero(&args[0], dom, 0),
        _ => false,
    }
}

fn trig_denom_nonzero(denom_func: FuncKind, arg: &Expr, dom: &Domain) -> bool {
    if let Some(val) = trig_equiv_angles::special_value(denom_func, arg) {
        return !is_exact_zero_literal(&val);
    }
    if arg.free_symbols().is_empty() {
        return false;
    }
    proven_nonzero(&Expr::func(denom_func, vec![arg.clone()]), dom, 0)
}

/// Checks every even radical/fractional power in `expr` is non-negative on every side
/// approached by `dir` at `point`.
pub(super) fn radicands_valid_near_point(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    dom: &Domain,
    depth: usize,
) -> bool {
    if depth > MAX_SIMPLIFY_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            radicand_nonneg_on_sides(&args[0], var, point, dir, dom)
                && radicands_valid_near_point(&args[0], var, point, dir, dom, next)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let even = exact_eval::constant_rational(&args[0])
                .filter(crate::num::Rat::is_integer)
                .and_then(|v| v.numer().to_i64())
                .is_some_and(|k| k >= 2 && k % 2 == 0);
            (!even || radicand_nonneg_on_sides(&args[1], var, point, dir, dom))
                && radicands_valid_near_point(&args[1], var, point, dir, dom, next)
        }
        Expr::Pow(base, exp) => {
            let even = exact_eval::constant_rational(exp).is_some_and(|r| {
                r.denom()
                    .checked_rem_euclid(&crate::num::Int::from_i64(2))
                    .is_ok_and(|rem| rem.is_zero())
            });
            (!even || radicand_nonneg_on_sides(base, var, point, dir, dom))
                && radicands_valid_near_point(base, var, point, dir, dom, next)
                && radicands_valid_near_point(exp, var, point, dir, dom, next)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => items
            .iter()
            .all(|e| radicands_valid_near_point(e, var, point, dir, dom, next)),
        _ => true,
    }
}

fn radicand_nonneg_on_sides(
    radicand: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    dom: &Domain,
) -> bool {
    let Some(at_pt) = eval_defined_at_point(radicand, var, point, dom) else {
        return false;
    };
    if proven_positive(&at_pt, dom, 0) {
        return true;
    }
    if !is_exact_zero_literal(&at_pt) {
        return false;
    }
    let mut cur = radicand.clone();
    for order in 1..=6usize {
        let Ok(next) = diff::differentiate(&cur, var) else {
            return false;
        };
        cur = next;
        let Some(val) = eval_defined_at_point(&cur, var, point, dom) else {
            return false;
        };
        if is_exact_zero_literal(&val) {
            continue;
        }
        let Some(s) = expr_sign(&val, dom, 0) else {
            return false;
        };
        let ok_right = s > 0;
        let ok_left = if order % 2 == 1 { s < 0 } else { s > 0 };
        return match dir {
            LimitDir::Right => ok_right,
            LimitDir::Left => ok_left,
            LimitDir::Both => ok_left && ok_right,
        };
    }
    false
}

pub(super) fn fold_exact_trig(kind: FuncKind, arg: &Expr) -> Option<Expr> {
    if matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return trig_equiv_angles::special_value(kind, arg);
    }
    if kind == FuncKind::Tan {
        let s = trig_equiv_angles::special_value(FuncKind::Sin, arg)?;
        let c = trig_equiv_angles::special_value(FuncKind::Cos, arg)?;
        if is_exact_zero_literal(&c) {
            return None;
        }
        return Some(if is_exact_zero_literal(&s) {
            Expr::int(0)
        } else {
            Expr::mul(vec![s, Expr::pow(c, Expr::int(-1))])
        });
    }
    if kind == FuncKind::Sec {
        let c = trig_equiv_angles::special_value(FuncKind::Cos, arg)?;
        return (!is_exact_zero_literal(&c)).then(|| Expr::pow(c, Expr::int(-1)));
    }
    None
}

pub(super) fn is_exact_zero_literal(expr: &Expr) -> bool {
    exact_eval::constant_rational(expr).is_some_and(|r| r.is_zero())
        || eval::eval_diff_is_zero(expr, &Expr::int(0))
}

pub(super) fn is_exact_one_literal(expr: &Expr) -> bool {
    exact_eval::constant_rational(expr).is_some_and(|r| r.is_one())
        || eval::eval_diff_is_zero(expr, &Expr::int(1))
}

pub(super) fn proven_positive(expr: &Expr, dom: &Domain, depth: usize) -> bool {
    expr_sign(expr, dom, depth) == Some(1)
}

pub(super) fn expr_sign(expr: &Expr, dom: &Domain, depth: usize) -> Option<i8> {
    if depth > 16 {
        return None;
    }
    if matches!(expr, Expr::Const(MathConst::E | MathConst::Pi)) {
        return Some(1);
    }
    if let Some(ord) = m4_support::sign_of(expr) {
        return match ord {
            Ordering::Greater => Some(1),
            Ordering::Less => Some(-1),
            Ordering::Equal => None,
        };
    }
    let mut req = BTreeSet::new();
    req.insert(Constraint::Positive(expr.clone()));
    if covers_set(dom, &req).is_ok() {
        return Some(1);
    }
    match expr {
        Expr::Add(items) if !items.is_empty() => {
            let first = expr_sign(&items[0], dom, depth + 1)?;
            items[1..]
                .iter()
                .all(|i| expr_sign(i, dom, depth + 1) == Some(first))
                .then_some(first)
        }
        Expr::Mul(items) if !items.is_empty() => items
            .iter()
            .try_fold(1i8, |acc, i| Some(acc * expr_sign(i, dom, depth + 1)?)),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            (expr_sign(&args[0], dom, depth + 1) == Some(1)).then_some(1)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let k = exact_eval::constant_rational(&args[0])
                .filter(crate::num::Rat::is_integer)
                .and_then(|r| r.numer().to_i64())?;
            (k >= 2 && expr_sign(&args[1], dom, depth + 1) == Some(1)).then_some(1)
        }
        Expr::Pow(base, exp) => {
            if !is_defined_at_point(exp, dom, 0) {
                return None;
            }
            if expr_sign(base, dom, depth + 1) == Some(1) {
                return Some(1);
            }
            if exact_eval::constant_rational(exp).is_some_and(|r| {
                r.is_integer()
                    && r.numer()
                        .checked_rem_euclid(&crate::num::Int::from_i64(2))
                        .is_ok_and(|rem| rem.is_zero())
            }) && proven_nonzero(base, dom, depth + 1)
            {
                return Some(1);
            }
            None
        }
        _ => None,
    }
}

pub(super) fn proven_nonzero(expr: &Expr, dom: &Domain, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    if expr_sign(expr, dom, depth).is_some() {
        return true;
    }
    if let Some(val) = exact_eval::constant_expr_value(expr) {
        return !val.is_zero();
    }
    let mut req = BTreeSet::new();
    req.insert(Constraint::NonZero(expr.clone()));
    if covers_set(dom, &req).is_ok() {
        return true;
    }
    match expr {
        Expr::Mul(items) => {
            !items.is_empty() && items.iter().all(|i| proven_nonzero(i, dom, depth + 1))
        }
        Expr::Pow(base, exp) => {
            is_defined_at_point(exp, dom, 0) && proven_nonzero(base, dom, depth + 1)
        }
        _ => false,
    }
}
