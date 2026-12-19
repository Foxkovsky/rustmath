//! Modulus tests for complex sequences with an integer index.
use super::super::kernels::KernelOutcome;
use super::super::{
    complex::{eval, norm_surd, rect_expr},
    series_analytic::{answer, trace},
};
use crate::ast::{Expr, SeriesTestKind as T, SymbolId};
pub(super) fn kernel(node: &Expr) -> Option<KernelOutcome> {
    let Expr::Sum {
        body,
        var,
        lower,
        upper,
    } = node
    else {
        return None;
    };
    if !upper.is_pos_infinity() {
        return None;
    }
    solve(
        node,
        body,
        var,
        super::super::series_conv::int_value(lower)?,
    )
}
use crate::poly::unipoly::series::Modulus;

pub(super) fn solve(node: &Expr, body: &Expr, var: &SymbolId, m: i64) -> Option<KernelOutcome> {
    let form = Modulus::parse(body, var)?;
    let one = eval(&Expr::int(1), 0).ok()?;
    let (test, ok, norm, sum) = match &form {
        Modulus::UnitPhase if m > 0 => (T::LimitComparison, true, Expr::int(1), None),
        Modulus::Geometric(r) if (0..=128).contains(&m) => {
            let z = eval(r, 0).ok()?;
            let q = norm_surd(&z).ok()?;
            if q.is_zero() && m == 0 {
                return None;
            }
            let ok = q.checked_sub(&one.re).ok()?.sign_real().ok()?.is_lt();
            let sum = if ok {
                let head = (0..m).try_fold(one.clone(), |a, _| a.mul(&z).ok())?;
                Some(rect_expr(&head.mul(&one.sub(&z).ok()?.inverse().ok()?).ok()?).ok()?)
            } else {
                None
            };
            (
                if ok {
                    T::Geometric
                } else {
                    T::NthTermDivergence
                },
                ok,
                q.to_expr(),
                sum,
            )
        }
        Modulus::Ratio(r) if m > 0 => {
            let q = norm_surd(&eval(r, 0).ok()?).ok()?;
            let cmp = q.checked_sub(&one.re).ok()?.sign_real().ok()?;
            if cmp.is_eq() || q.is_zero() {
                return None;
            }
            (T::RatioTest, cmp.is_lt(), q.to_expr(), None)
        }
        _ => return None,
    };
    let (first, last) = form.rows(var, norm, sum.as_ref());
    trace(
        node,
        answer(test, ok, sum),
        "limit_infinity",
        first,
        "series_convergence_test",
        last,
    )
}
