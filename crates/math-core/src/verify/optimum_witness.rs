//! Exact evaluation of witnesses and domain restrictions.

pub(super) use crate::ast::literal::rational as rat_to_expr;
use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{BaseSet, Domain, Expr, FuncKind, RelOp, SymbolId};

use super::super::{
    calc_deriv_equiv, domain_check, domain_check_const, eval, exact_eval, multisurd,
    trig_v43_interval_verify,
};
use super::parse::OptBounds;

/// Parses a witness map `System([v1 = val1, v2 = val2, ...])` or single `v = val`.
pub(super) fn parse_witness_map(expr: &Expr) -> Option<BTreeMap<SymbolId, Expr>> {
    let mut out = BTreeMap::new();
    match expr {
        Expr::System(rows) if !rows.is_empty() => {
            for row in rows {
                let Expr::Rel(RelOp::Eq, l, r) = row else {
                    return None;
                };
                let Expr::Symbol(s) = l.as_ref() else {
                    return None;
                };
                if !r.free_symbols().is_empty() {
                    return None;
                }
                out.insert(s.clone(), r.as_ref().clone());
            }
            Some(out)
        }
        Expr::Rel(RelOp::Eq, l, r) => {
            let Expr::Symbol(s) = l.as_ref() else {
                return None;
            };
            if !r.free_symbols().is_empty() {
                return None;
            }
            out.insert(s.clone(), r.as_ref().clone());
            Some(out)
        }
        _ => None,
    }
}

/// Simultaneous substitution of every symbol in `env` into `expr`.
pub(super) fn subst_many(expr: &Expr, env: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => env.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| subst_many(e, env)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| subst_many(e, env)).collect()),
        Expr::Pow(b, e) => Expr::pow(subst_many(b, env), subst_many(e, env)),
        Expr::Func(k, args) => Expr::func(*k, args.iter().map(|a| subst_many(a, env)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, subst_many(l, env), subst_many(r, env)),
        Expr::System(xs) => Expr::system(xs.iter().map(|e| subst_many(e, env)).collect()),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|a| subst_many(a, env)).collect(),
        ),
        other => other.clone(),
    }
}

/// Checks whether closed constant `pt` belongs to `bounds`.
pub(super) fn point_in_opt_bounds(pt: &Expr, bounds: &OptBounds) -> Option<bool> {
    if !pt.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(pt, BaseSet::Real).is_err()
    {
        return Some(false);
    }
    if let Some((lo, closed)) = &bounds.lo {
        let ord = trig_v43_interval_verify::cmp_const_real(pt, lo)?;
        if ord == Ordering::Less || (ord == Ordering::Equal && !closed) {
            return Some(false);
        }
    }
    if let Some((hi, closed)) = &bounds.hi {
        let ord = trig_v43_interval_verify::cmp_const_real(pt, hi)?;
        if ord == Ordering::Greater || (ord == Ordering::Equal && !closed) {
            return Some(false);
        }
    }
    Some(true)
}

/// Certifies that `expr` evaluated at `var = pt` is defined over `R` and equals `target`.
pub(super) fn eval_matches(expr: &Expr, var: &SymbolId, pt: &Expr, target: &Expr) -> bool {
    if !pt.free_symbols().is_empty() || !target.free_symbols().is_empty() {
        return false;
    }
    let raw = domain_check::substitute_expr(expr, var, pt);
    eval_closed_matches(&raw, target)
}

/// Certifies that a closed real expression `raw` is defined over `R` and equals `target`.
pub(super) fn eval_closed_matches(raw: &Expr, target: &Expr) -> bool {
    if !raw.free_symbols().is_empty() || !target.free_symbols().is_empty() {
        return false;
    }
    if !valid_powers(raw, None)
        || !valid_powers(target, None)
        || domain_check_const::reject_unsatisfiable_const(raw, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(target, BaseSet::Real).is_err()
    {
        return false;
    }
    let simplified = simplify_abs_prime_powers(&trig_v43_interval_verify::simplify_const(raw, 0));
    let target_s = simplify_abs_prime_powers(&trig_v43_interval_verify::simplify_const(target, 0));
    if domain_check_const::reject_unsatisfiable_const(&simplified, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&target_s, BaseSet::Real).is_err()
    {
        return false;
    }
    trig_v43_interval_verify::const_eq(&simplified, &target_s)
        || eval::eval_diff_is_zero(&simplified, &target_s)
        || multisurd::constant_radical_equal(&simplified, &target_s)
        || calc_deriv_equiv::equivalent_in_domain(&simplified, &target_s, &Domain::real())
}

fn simplify_abs_prime_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = simplify_abs_prime_powers(&args[0]);
            if let Some(pp) = multisurd::eval_prime_power(&inner, 0) {
                return if pp.coeff.is_negative() {
                    Expr::mul(vec![Expr::int(-1), inner])
                } else {
                    inner
                };
            }
            Expr::func(FuncKind::Abs, vec![inner])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(simplify_abs_prime_powers).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(simplify_abs_prime_powers).collect()),
        Expr::Pow(b, e) => Expr::pow(simplify_abs_prime_powers(b), simplify_abs_prime_powers(e)),
        other => other.clone(),
    }
}

/// Checks if a single relation holds at closed `env`.
pub(super) fn rel_holds_at_env(rel: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let sl = trig_v43_interval_verify::simplify_const(&subst_many(l, env), 0);
    let sr = trig_v43_interval_verify::simplify_const(&subst_many(r, env), 0);
    if !sl.free_symbols().is_empty()
        || !sr.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(&sl, BaseSet::Real).is_err()
        || domain_check_const::reject_unsatisfiable_const(&sr, BaseSet::Real).is_err()
    {
        return false;
    }
    if matches!(op, RelOp::Eq) {
        return eval_closed_matches(&sl, &sr);
    }
    let Some(ord) = trig_v43_interval_verify::cmp_const_real(&sl, &sr) else {
        return false;
    };
    match op {
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
        RelOp::Eq => ord == Ordering::Equal,
    }
}

/// Extracts an exact positive integer from a closed `Expr`.
pub(super) fn exact_pos_int(expr: &Expr) -> Option<i64> {
    let r = exact_eval::constant_rational(expr)?;
    r.is_integer()
        .then(|| r.numer().to_i64())
        .flatten()
        .filter(|&v| v >= 1)
}

/// A zero or negative power in the original syntax still requires its base
/// to be nonzero at the point, even when a surrounding product is zero.
fn valid_powers(e: &Expr, at: Option<(&SymbolId, &Expr)>) -> bool {
    if let Expr::Pow(base, exponent) = e {
        let q = match at {
            Some((x, t)) => {
                exact_eval::constant_rational(&domain_check::substitute_expr(exponent, x, t))
            }
            None => exact_eval::constant_rational(exponent),
        };
        if q.is_some_and(|n| !n.is_positive()) {
            let sign = match at {
                Some((x, t)) => guard_sign(base, x, t),
                None => trig_v43_interval_verify::cmp_const_real(base, &Expr::int(0)),
            };
            if sign.is_none_or(|s| s == Ordering::Equal) {
                return false;
            }
        }
    }
    !e.any_child(|child| !valid_powers(child, at))
}

pub(super) fn admissible(domain: &Domain, var: &SymbolId, point: &Expr) -> bool {
    if !point.free_symbols().is_empty()
        || !valid_powers(point, None)
        || domain_check_const::reject_unsatisfiable_const(point, BaseSet::Real).is_err()
    {
        return false;
    }
    domain.constraints.iter().all(|guard| {
        if !valid_powers(guard.expr(), Some((var, point))) {
            return false;
        }
        if let Some(t) = exact_eval::constant_expr_value(point)
            && let Some(ok) = domain_check::constraint_holds(guard, var, &t)
        {
            return ok;
        }
        guard_sign(guard.expr(), var, point).is_some_and(|s| guard.accepts(s))
    })
}

pub(super) fn defined_at(opt: &super::parse::UnivarOpt, point: &Expr) -> bool {
    let raw = domain_check::substitute_expr(&opt.obj, &opt.var, point);
    domain_check_const::reject_unsatisfiable_const(&raw, BaseSet::Real).is_ok()
        && valid_powers(&opt.obj, Some((&opt.var, point)))
}

fn guard_sign(e: &Expr, var: &SymbolId, point: &Expr) -> Option<Ordering> {
    let raw = domain_check::substitute_expr(e, var, point);
    if !raw.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(&raw, BaseSet::Real).is_err()
    {
        return None;
    }
    if let Some(sign) = trig_v43_interval_verify::cmp_const_real(&raw, &Expr::int(0)) {
        return Some(sign);
    }
    let Expr::Func(FuncKind::Log, args) = point else {
        return None;
    };
    let [t, base] = args.as_slice() else {
        return None;
    };
    crate::poly::exponential::guard_sign(
        e,
        var,
        &exact_eval::constant_rational(base)?,
        &exact_eval::constant_expr_value(t)?,
    )
}
