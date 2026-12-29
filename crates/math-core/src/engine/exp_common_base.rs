//! Prime-factorized common-base reducer for rational-base exponential products,
//! quotients, roots, and nested powers in equations.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::rational::{RationalForm, extract_rational};

use super::transcendental_eq::TransSolution;

/// In an equation the nonunit common base can be increasing or decreasing.
fn common_base_exp_diff(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalForm>, Unsupported> {
    let Some(map) = super::exp_subst_common::prime_terms(left, right) else {
        return Ok(None);
    };
    let mut reference = None;
    for terms in map.into_values() {
        let sum = if terms.len() == 1 {
            terms[0].clone()
        } else {
            Expr::add(terms)
        };
        let Some(form) = extract_rational(&sum, var)? else {
            return Ok(None);
        };
        if form.numer.is_zero() {
            continue;
        }
        if let Some(first) = &reference {
            if rational_const_ratio(&form, first)?.is_none() {
                return Ok(None);
            }
        } else {
            reference = Some(form);
        }
    }
    // Prime exponents are rational multiples of the first one. Clearing
    // denominators leaves its prime with nonzero valuation, so the common
    // base cannot be one. No power product needs to be constructed.
    Ok(reference)
}

pub(crate) fn common_base_eq_reduction(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let (lhs, rhs) = match collect_products(left, right) {
        Some(pair) => pair,
        None => (left.clone(), right.clone()),
    };
    if let Some(diff) = common_base_exp_diff(&lhs, &rhs, var)? {
        let expr = if diff.denom.degree().is_none_or(|d| d == 0) {
            diff.numer.to_expr(var)
        } else {
            Expr::mul(vec![
                diff.numer.to_expr(var),
                Expr::pow(diff.denom.to_expr(var), Expr::int(-1)),
            ])
        };
        return Ok(Some(Expr::rel(RelOp::Eq, expr, Expr::int(0))));
    }
    Ok(log_product(left, right, var))
}

pub(super) fn log_product(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Expr> {
    use super::exp_subst_common::{has_bare_var_log, try_common_base_nonpoly};
    if !has_bare_var_log(left, var) && !has_bare_var_log(right, var) {
        return None;
    }
    let equation = try_common_base_nonpoly(left, right, var)?;
    let (a, b) = super::alg_eq::equation_parts(&equation)?;
    super::ineq_poly_log_x::linear_in_log(a, b, var)?;
    Some(equation)
}

fn collect_products(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    if !matches!(left, Expr::Add(_)) && !matches!(right, Expr::Add(_)) {
        return None;
    }
    let mut terms = vec![left.clone()];
    let subtrahends = match right {
        Expr::Add(items) => &items[..],
        _ => std::slice::from_ref(right),
    };
    terms.extend(
        subtrahends
            .iter()
            .map(|r| Expr::mul(vec![Expr::int(-1), r.clone()])),
    );
    let Expr::Add(items) = canon(&Expr::add(terms)).ok()? else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let (lhs, rhs) = match (has_neg_coeff(a), has_neg_coeff(b)) {
        (true, false) => (b, a),
        (false, true) => (a, b),
        _ => return None,
    };
    Some((
        lhs.clone(),
        canon(&Expr::mul(vec![Expr::int(-1), rhs.clone()])).ok()?,
    ))
}

fn has_neg_coeff(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => v.is_negative(),
        Expr::Rat(r) => r.is_negative(),
        Expr::Mul(items) => items.iter().filter(|i| has_neg_coeff(i)).count() % 2 == 1,
        _ => false,
    }
}

fn rational_const_ratio(a: &RationalForm, b: &RationalForm) -> Result<Option<Rat>, Unsupported> {
    let lhs = a.numer.checked_mul(&b.denom)?;
    let rhs = b.numer.checked_mul(&a.denom)?;
    Ok(super::exp_subst_common::poly_const_ratio(&lhs, &rhs))
}

/// A cancelling exponent still restricts the original domain. Evaluate
/// its poles before emitting roots, with their polynomial multiplicities.
pub(super) fn filter_poles(
    mut result: TransSolution,
    problem: &Expr,
    var: &SymbolId,
) -> Result<TransSolution, Unsupported> {
    let TransSolution::Roots { kept, discarded } = &mut result else {
        return Ok(result);
    };
    let guards: Vec<_> = super::radical_eq::expression_guards(problem, var)
        .into_iter()
        .filter_map(|c| match c {
            Constraint::NonZero(e) => Some(e),
            _ => None,
        })
        .collect();
    if !guards.is_empty() {
        for root in std::mem::take(kept) {
            if super::alg_eq::guards_hold(&guards, var, &root.expr)? {
                kept.push(root);
            } else {
                discarded.push(root.expr);
            }
        }
    }
    Ok(result)
}
