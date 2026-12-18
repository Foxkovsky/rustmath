//! Verify the variable factor and evaluate the exact induced series at both endpoints.
use super::m4_support::{int_value, rat_value};
use super::numeric_eval::rat_expr;
use super::series_analytic::rows;
use super::series_comparison::flatten;
use super::series_verify::SumParts;
use crate::ast::{ConvergenceVerdict, Endpoint, Expr, SeriesConvergence, SeriesTestKind, Step};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn check(parts: &SumParts, step: &Step, series: &SeriesConvergence) -> Option<bool> {
    if int_value(&parts.lower)? < 1
        || series.sum.is_some()
        || series.verdict != ConvergenceVerdict::ConvergesAbsolutely
        || series.test != SeriesTestKind::RatioTest
    {
        return None;
    }
    let n = Expr::Symbol(parts.var.clone());
    let (p, slope, offset) = coefficient(parts)?;
    // The nth root tends to |slope*x + offset|, since n^(-p/n) tends to one.
    let center = offset.neg_val().checked_div(&slope).ok()?;
    let radius = slope.abs().checked_recip().ok()?;
    if series.radius.as_ref() != Some(&rat_expr(&radius)) {
        return None;
    }
    let interval = series.interval.as_ref()?;
    let endpoint = |bound: &crate::ast::Bound, point: Rat| {
        let Endpoint::Finite(x) = bound.endpoint() else {
            return None;
        };
        if *x != rat_expr(&point) {
            return None;
        }
        let ratio = slope.checked_mul(&point).ok()?.checked_add(&offset).ok()?;
        if !ratio.abs().is_one() || bound.is_inclusive() != (ratio.is_negative() || p > 1) {
            return None;
        }
        let term = Expr::pow(n.clone(), Expr::int(-p));
        let term = if ratio.is_negative() {
            Expr::mul(vec![Expr::pow(Expr::int(-1), n.clone()), term])
        } else {
            term
        };
        Some((x.clone(), term))
    };
    let (lo, a) = endpoint(interval.lower(), center.checked_sub(&radius).ok()?)?;
    let (hi, b) = endpoint(interval.upper(), center.checked_add(&radius).ok()?)?;
    Some(rows(
        step,
        &[("x_0", rat_expr(&center)), ("R", rat_expr(&radius))],
        &[("x_1", lo), ("a_n", a), ("x_2", hi), ("b_n", b)],
    ))
}

fn coefficient(parts: &SumParts) -> Option<(i64, Rat, Rat)> {
    let n = Expr::Symbol(parts.var.clone());
    // A canceled reciprocal of the variable factor would leave a hole at the center.
    if variable_denominator(&parts.body, &parts.var) {
        return None;
    }
    let mut factors = Vec::new();
    flatten(&parts.body, 1, &mut factors)?;
    let mut base = None;
    let mut p = 0i64;
    let mut scale = Rat::one();
    for (f, k) in factors {
        if *f == n {
            p = p.checked_sub(k)?;
            continue;
        }
        if int_value(f) == Some(1) {
            continue;
        }
        let Expr::Pow(b, e) = f else { return None };
        if **e != n {
            return None;
        }
        if let Some(q) = rat_value(b) {
            if q.is_zero() {
                return None;
            }
            scale = scale
                .checked_mul(&q.checked_pow(i32::try_from(k).ok()?).ok()?)
                .ok()?;
        } else {
            if k != 1 || base.is_some() || b.free_symbols().contains(&parts.var) {
                return None;
            }
            let x = b.free_symbols().into_iter().next()?;
            base = Some(UniPoly::from_expr(b, &x).ok()??);
        }
    }
    let base = base?;
    if base.degree() != Some(1) || p <= 0 {
        return None;
    }
    let slope = base.coeff(1).checked_mul(&scale).ok()?;
    let offset = base.coeff(0).checked_mul(&scale).ok()?;
    Some((p, slope, offset))
}

fn variable_denominator(f: &Expr, n: &crate::ast::SymbolId) -> bool {
    matches!(f,Expr::Pow(b,e) if int_value(e).is_some_and(|k|k<0) && b.free_symbols().iter().any(|x|x!=n))
        || f.any_child(|child| variable_denominator(child, n))
}
