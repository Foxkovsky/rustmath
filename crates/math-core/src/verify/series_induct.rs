//! Independent recurrence normalization for finite-sum mathematical induction proofs.
//!
//! Applies only exact algebraic recurrences (`(n+1)! = (n+1)*n!`, `n! = n*(n-1)!`,
//! `b^(a*n+c) = b^c * (b^a)^n`, and concrete small integer factorials) before delegating
//! to exact rational identity checking.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::poly::unipoly::UniPoly;

use super::exact_eval;
use super::m4_support::same;
use super::numeric_eval;

/// Checks `lhs == rhs` directly or after exact factorial/exponential recurrence normalization.
pub(super) fn same_inductive(lhs: &Expr, rhs: &Expr, index: &SymbolId) -> bool {
    if same(lhs, rhs) {
        return true;
    }
    let nl = norm_inductive(lhs, index, 0);
    let nr = norm_inductive(rhs, index, 0);
    same(&nl, &nr)
}

/// Independently proves `sum_{var=lower}^{upper} body == closed` by mathematical induction
/// when `upper = limit_var + shift` (`shift in -2..=2`) and `lower` is an integer.
pub(super) fn verify_shifted_sum_closed(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    closed: &Expr,
    limit_var: &SymbolId,
) -> bool {
    let Some(lower_i64) = super::m4_support::int_value(lower) else {
        return false;
    };
    if super::series_classical_sums::body_has_pole_from(body, var, lower_i64) {
        return false;
    }
    let Ok(Some(u_poly)) = UniPoly::from_expr(upper, limit_var) else {
        return false;
    };
    if u_poly.degree() != Some(1) || !u_poly.coeff(1).is_one() || !u_poly.coeff(0).is_integer() {
        return false;
    }
    let Some(shift) = u_poly
        .coeff(0)
        .numer()
        .to_i64()
        .filter(|s| (-2..=2).contains(s))
    else {
        return false;
    };
    if var == limit_var || body.free_symbols().contains(limit_var) {
        return false;
    }
    let Some(base_n) = lower_i64.checked_sub(shift) else {
        return false;
    };
    let base_closed = super::domain_check::substitute_expr(closed, limit_var, &Expr::int(base_n));
    let base_body = super::domain_check::substitute_expr(body, var, lower);
    if !same_inductive(&base_closed, &base_body, limit_var) {
        return false;
    }
    let prev = Expr::add(vec![
        Expr::Symbol(limit_var.clone()),
        Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
    ]);
    let closed_prev = super::domain_check::substitute_expr(closed, limit_var, &prev);
    let diff = Expr::add(vec![
        closed.clone(),
        Expr::mul(vec![Expr::int(-1), closed_prev]),
    ]);
    let body_at_upper = super::domain_check::substitute_expr(body, var, upper);
    same_inductive(&diff, &body_at_upper, limit_var)
}

fn norm_inductive(expr: &Expr, index: &SymbolId, depth: usize) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
            norm_factorial(&args[0], index, next)
        }
        Expr::Pow(b, e) => norm_pow(b, e, index, next),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| norm_inductive(i, index, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| norm_inductive(i, index, next))
                .collect(),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| norm_inductive(a, index, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn norm_factorial(arg: &Expr, index: &SymbolId, next: usize) -> Expr {
    if let Some(k) = exact_eval::constant_rational(arg)
        .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
        && (0..=12).contains(&k)
    {
        let mut acc = 1_i64;
        for m in 2..=k {
            acc = acc.saturating_mul(m);
        }
        return Expr::int(acc);
    }
    if let Ok(Some(p)) = UniPoly::from_expr(arg, index)
        && p.degree() == Some(1)
        && p.coeff(1).is_one()
        && p.coeff(0).is_integer()
    {
        let atom = Expr::Symbol(SymbolId::new("__ind_fact_n"));
        match p.coeff(0).numer().to_i64() {
            Some(0) => return atom,
            Some(1) => {
                return Expr::mul(vec![
                    Expr::add(vec![Expr::Symbol(index.clone()), Expr::int(1)]),
                    atom,
                ]);
            }
            Some(-1) => {
                return Expr::mul(vec![
                    atom,
                    Expr::pow(Expr::Symbol(index.clone()), Expr::int(-1)),
                ]);
            }
            _ => {}
        }
    }
    Expr::func(FuncKind::Factorial, vec![norm_inductive(arg, index, next)])
}

fn norm_pow(b: &Expr, e: &Expr, index: &SymbolId, next: usize) -> Expr {
    if let Some(br) = exact_eval::constant_rational(b)
        && br.is_positive()
        && let Ok(Some(ep)) = UniPoly::from_expr(e, index)
        && ep.degree() == Some(1)
        && let Some(a) = ep
            .coeff(1)
            .is_integer()
            .then(|| ep.coeff(1).numer().to_i64())
            .flatten()
        && let Some(c) = ep
            .coeff(0)
            .is_integer()
            .then(|| ep.coeff(0).numer().to_i64())
            .flatten()
        && let (Ok(a32), Ok(c32)) = (i32::try_from(a), i32::try_from(c))
        && a32.unsigned_abs() <= 8
        && c32.unsigned_abs() <= 16
        && let (Ok(eff), Ok(scale)) = (br.checked_pow(a32), br.checked_pow(c32))
    {
        let (canon_base, invert) = if eff < crate::num::Rat::one() {
            match crate::num::Rat::one().checked_div(&eff) {
                Ok(inv) => (inv, true),
                Err(_) => (eff, false),
            }
        } else {
            (eff, false)
        };
        let name = format!("__ind_pow_{}_{}", canon_base.numer(), canon_base.denom());
        let atom = Expr::Symbol(SymbolId::new(&name));
        let pow_node = if invert {
            Expr::pow(atom, Expr::int(-1))
        } else {
            atom
        };
        return Expr::mul(vec![numeric_eval::rat_expr(&scale), pow_node]);
    }
    Expr::pow(
        norm_inductive(b, index, next),
        norm_inductive(e, index, next),
    )
}
