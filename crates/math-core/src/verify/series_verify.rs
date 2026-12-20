//! Independent M4 series certificates: finite sums, convergence tests, and
//! power-series radius/interval checks. Numeric-only limits never become
//! `Proved`.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Confidence, Expr, MAX_FINITE_SUM_DIRECT, SeriesCheckKind, SeriesConvergence, Step,
    SymbolId, VerifyFailure,
};

use super::domain_check::substitute_expr;
use super::m4_support::{self, gate, int_value, same, sign_of};
use super::numeric_eval;

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for every `SeriesCheck` obligation.
pub(super) fn check_series(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
    kind: SeriesCheckKind,
) -> Check {
    let series = match ctx.answer {
        Some(Answer::Series(value)) => Some(value),
        _ => None,
    };
    let result = match kind {
        SeriesCheckKind::FiniteDirect => finite_direct(ctx, step),
        SeriesCheckKind::Telescoping => telescoping(ctx, step),
        SeriesCheckKind::GeometricSum => geometric_sum(ctx, step, series),
        SeriesCheckKind::ConvergenceTest => {
            super::series_convergence::convergence_test(ctx, step, series)
        }
        SeriesCheckKind::PowerRadiusAndInterval => {
            super::series_convergence::radius_and_interval(ctx, step, series)
        }
    };
    gate(result, step)
}

pub(super) fn sum_parts(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
) -> Option<SumParts> {
    let node = match ctx.original_problem {
        Expr::Sum { .. } => ctx.original_problem,
        _ => match &step.before {
            Expr::Sum { .. } => &step.before,
            _ => return None,
        },
    };
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = node
    else {
        return None;
    };
    if upper.is_pos_infinity() && undefined_term(body, var, int_value(lower)?) {
        return None;
    }
    Some(SumParts {
        body: body.as_ref().clone(),
        var: var.clone(),
        lower: lower.as_ref().clone(),
        upper: upper.as_ref().clone(),
    })
}

// Polynomial extraction treats u^0 as one, even at a zero of u.
fn undefined_term(expr: &Expr, index: &SymbolId, lower: i64) -> bool {
    if let Expr::Func(crate::ast::FuncKind::Factorial, args) = expr {
        let [arg] = args.as_slice() else { return true };
        let Ok(Some(poly)) = crate::poly::unipoly::UniPoly::from_expr(arg, index) else {
            return true;
        };
        let slope = poly.coeff(1);
        let start = crate::num::Rat::from_i64(lower);
        if poly.coeffs().len() > 2
            || slope.is_negative()
            || !slope.is_integer()
            || !poly.coeff(0).is_integer()
            || !slope
                .checked_mul(&start)
                .and_then(|v| v.checked_add(&poly.coeff(0)))
                .is_ok_and(|v| !v.is_negative())
        {
            return true;
        }
    }
    if let Expr::Pow(base, exp) = expr
        && int_value(exp) == Some(0)
        && crate::poly::unipoly::UniPoly::from_expr(base, index)
            .ok()
            .flatten()
            .is_none_or(|poly| {
                super::series_classical_sums::poly_has_int_root_on(&poly, lower, None)
            })
    {
        return true;
    }
    expr.any_child(|e| undefined_term(e, index, lower))
}

pub(super) struct SumParts {
    pub(super) body: Expr,
    pub(super) var: SymbolId,
    pub(super) lower: Expr,
    pub(super) upper: Expr,
}

fn claimed(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
    series: Option<&SeriesConvergence>,
) -> Expr {
    match ctx.answer {
        Some(Answer::Expr(value)) => value.clone(),
        Some(Answer::Series(value)) => value.sum.clone().unwrap_or_else(|| step.after.clone()),
        _ => series
            .and_then(|value| value.sum.clone())
            .unwrap_or_else(|| step.after.clone()),
    }
}

fn finite_direct(ctx: &super::obligations::VerificationContext<'_>, step: &Step) -> Check {
    let parts = sum_parts(ctx, step).ok_or(VerifyFailure::SeriesMismatch)?;
    let (Some(lower), Some(upper)) = (int_value(&parts.lower), int_value(&parts.upper)) else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    if upper < lower {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let span = upper
        .checked_sub(lower)
        .ok_or(VerifyFailure::BudgetExceeded("sum_direct_budget"))?;
    if span > MAX_FINITE_SUM_DIRECT {
        return Err(VerifyFailure::BudgetExceeded("finite_sum_direct"));
    }
    let real = crate::ast::Domain::real();
    let mut terms = Vec::new();
    for k in lower..=upper {
        let term = substitute_expr(&parts.body, &parts.var, &Expr::int(k));
        if super::domain_check::check_domain(&real, &term, &Expr::int(0)).is_err() {
            return Err(VerifyFailure::SeriesMismatch);
        }
        terms.push(term);
    }
    let total = super::sum_step::add_terms_flat(terms).unwrap_or_else(|| Expr::int(0));
    if super::series_sums::same_with_const_sqrts(&total, &claimed(ctx, step, None)) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::SeriesMismatch)
    }
}

fn telescoping(ctx: &super::obligations::VerificationContext<'_>, step: &Step) -> Check {
    let parts = sum_parts(ctx, step).ok_or(VerifyFailure::SeriesMismatch)?;
    let closed = claimed(ctx, step, None);
    if let (Some(lower), Some(upper)) = (int_value(&parts.lower), int_value(&parts.upper)) {
        let expected =
            super::series_sums::concrete_telescope_boundary(&parts.body, &parts.var, lower, upper)
                .ok_or(VerifyFailure::SeriesMismatch)?;
        return if super::series_sums::same_with_const_sqrts(&expected, &closed) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::SeriesMismatch)
        };
    }
    if let Some(lower) = int_value(&parts.lower)
        && super::series_classical_sums::body_has_pole_from(&parts.body, &parts.var, lower)
    {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let Expr::Symbol(index) = &parts.upper else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    if index == &parts.var
        || parts.body.free_symbols().contains(index)
        || parts.lower.free_symbols().contains(index)
    {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let index = index.clone();
    let body_at_index = substitute_expr(&parts.body, &parts.var, &Expr::Symbol(index.clone()));
    let previous = Expr::add(vec![
        Expr::Symbol(index.clone()),
        Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
    ]);
    let closed_previous = substitute_expr(&closed, &index, &previous);
    let difference = Expr::add(vec![
        closed.clone(),
        Expr::mul(vec![Expr::int(-1), closed_previous]),
    ]);
    if !super::series_induct::same_inductive(&difference, &body_at_index, &index) {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let base_closed = substitute_expr(&closed, &index, &parts.lower);
    let base_body = substitute_expr(&parts.body, &parts.var, &parts.lower);
    if super::series_induct::same_inductive(&base_closed, &base_body, &index) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::SeriesMismatch)
    }
}

pub(super) fn ratio(body: &Expr, var: &SymbolId) -> Expr {
    let next = substitute_expr(
        body,
        var,
        &Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]),
    );
    let current = Expr::Symbol(var.clone());
    Expr::mul(vec![next, inverse(&substitute_expr(body, var, &current))])
}

pub(super) fn inverse(expr: &Expr) -> Expr {
    if let Expr::Pow(base, exponent) = expr
        && let Some(negated) = int_value(exponent).and_then(i64::checked_neg)
    {
        if negated == 1 {
            return base.as_ref().clone();
        }
        return Expr::pow(base.as_ref().clone(), Expr::int(negated));
    }
    Expr::pow(expr.clone(), Expr::int(-1))
}

pub(super) fn constant_ratio(body: &Expr, var: &SymbolId, sample: &Expr) -> Option<Expr> {
    if let Some(ratio) = geometric_ratio(body, var) {
        return Some(ratio);
    }
    let quotient = substitute_expr(&ratio(body, var), var, sample);
    if same(&ratio(body, var), &quotient) {
        Some(quotient)
    } else {
        None
    }
}

pub(super) fn geometric_ratio(body: &Expr, var: &SymbolId) -> Option<Expr> {
    if super::m4_support::is_zero(body) {
        return None;
    }
    if !body.free_symbols().contains(var) {
        return Some(Expr::int(1));
    }
    match body {
        Expr::Pow(base, exponent) if !base.free_symbols().contains(var) => {
            let slope = linear_slope(exponent, var)?;
            if slope.is_zero() {
                Some(Expr::int(1))
            } else {
                Some(Expr::pow(
                    base.as_ref().clone(),
                    numeric_eval::rat_expr(&slope),
                ))
            }
        }
        Expr::Pow(base, exponent) if !exponent.free_symbols().contains(var) => {
            let exp_rat = super::m4_support::rat_value(exponent)?;
            if !exp_rat.is_integer() {
                return None;
            }
            let inner = geometric_ratio(base, var)?;
            Some(Expr::pow(inner, exponent.as_ref().clone()))
        }
        Expr::Mul(items) => {
            let mut product = Expr::int(1);
            for item in items {
                product = Expr::mul(vec![product, geometric_ratio(item, var)?]);
            }
            Some(product)
        }
        _ => None,
    }
}

pub(super) fn linear_slope(expr: &Expr, var: &SymbolId) -> Option<crate::num::Rat> {
    match expr {
        Expr::Symbol(name) if name == var => Some(crate::num::Rat::one()),
        Expr::Int(_) | Expr::Rat(_) => Some(crate::num::Rat::zero()),
        Expr::Add(items) => items.iter().try_fold(crate::num::Rat::zero(), |sum, item| {
            sum.checked_add(&linear_slope(item, var)?).ok()
        }),
        Expr::Mul(items) => {
            let mut slope = crate::num::Rat::one();
            let mut seen = false;
            for item in items {
                if item.free_symbols().contains(var) {
                    if seen {
                        return None;
                    }
                    seen = true;
                    slope = slope.checked_mul(&linear_slope(item, var)?).ok()?;
                } else {
                    slope = slope.checked_mul(&m4_support::rat_value(item)?).ok()?;
                }
            }
            if !seen {
                return Some(crate::num::Rat::zero());
            }
            Some(slope)
        }
        _ => None,
    }
}

fn square(expr: &Expr) -> Expr {
    Expr::pow(expr.clone(), Expr::int(2))
}

pub(super) fn one_minus_square(expr: &Expr) -> Expr {
    Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), square(expr)]),
    ])
}

fn geometric_sum(
    ctx: &super::obligations::VerificationContext<'_>,
    step: &Step,
    series: Option<&SeriesConvergence>,
) -> Check {
    let parts = sum_parts(ctx, step).ok_or(VerifyFailure::SeriesMismatch)?;
    let sample = parts.lower.clone();
    let r =
        constant_ratio(&parts.body, &parts.var, &sample).ok_or(VerifyFailure::SeriesMismatch)?;
    let a0 = substitute_expr(&parts.body, &parts.var, &parts.lower);
    let value = claimed(ctx, step, series);
    if parts.upper.is_pos_infinity() {
        if let Some(lower) = int_value(&parts.lower)
            && super::series_classical_sums::body_has_pole_from(&parts.body, &parts.var, lower)
        {
            return Err(VerifyFailure::SeriesMismatch);
        }
        if !matches!(sign_of(&one_minus_square(&r)), Some(Ordering::Greater)) {
            return Err(VerifyFailure::SeriesMismatch);
        }
        let scaled = Expr::mul(vec![
            Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), r])]),
            value,
        ]);
        return if same(&scaled, &a0) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::SeriesMismatch)
        };
    }
    let (Some(lower), Some(upper)) = (int_value(&parts.lower), int_value(&parts.upper)) else {
        return Err(VerifyFailure::SeriesMismatch);
    };
    finite_geometric_sum(&parts, lower, upper, &a0, &r, &value)
}

fn finite_geometric_sum(
    parts: &SumParts,
    lower: i64,
    upper: i64,
    a0: &Expr,
    r: &Expr,
    value: &Expr,
) -> Check {
    if upper < lower
        || super::series_classical_sums::body_has_pole_on(
            &parts.body,
            &parts.var,
            lower,
            Some(upper),
        )
    {
        return Err(VerifyFailure::SeriesMismatch);
    }
    let count = upper
        .checked_sub(lower)
        .and_then(|span| span.checked_add(1))
        .ok_or(VerifyFailure::BudgetExceeded("sum_direct_budget"))?;
    let expected = if same(r, &Expr::int(1)) {
        Expr::mul(vec![Expr::int(count), a0.clone()])
    } else {
        Expr::mul(vec![
            a0.clone(),
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(r.clone(), Expr::int(count))]),
            ]),
            Expr::pow(
                Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![Expr::int(-1), r.clone()]),
                ]),
                Expr::int(-1),
            ),
        ])
    };
    if same(&expected, value) {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::SeriesMismatch)
    }
}
