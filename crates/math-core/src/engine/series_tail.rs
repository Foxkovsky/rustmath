//! Tail comparisons with exact thresholds and finite partial sums.
use super::{Expr, KernelOutcome, Rat, SeriesTestKind as T, SymbolId, answer, rat_expr, trace};
use crate::ast::MathConst;
use crate::poly::unipoly::series::{Tail, parse};

pub(super) fn solve(node: &Expr, body: &Expr, var: &SymbolId, m: i64) -> Option<KernelOutcome> {
    let tail = parse(body, var)?;
    let (test, ok, sum) = classify(&tail, m)?;
    let (first, last) = tail.rows(var, m, sum.as_ref())?;
    trace(
        node,
        answer(test, ok, sum),
        "limit_infinity",
        first,
        "series_convergence_test",
        last,
    )
}
fn classify(tail: &Tail, m: i64) -> Option<(T, bool, Option<Expr>)> {
    Some(match tail {
        Tail::Exponential if m == 0 => {
            let e = Expr::Const(MathConst::E);
            (
                T::Geometric,
                true,
                Some(Expr::mul(vec![
                    e.clone(),
                    Expr::pow(Expr::add(vec![e, Expr::int(-1)]), Expr::int(-1)),
                ])),
            )
        }
        Tail::Pair(a, b) if m == 0 && a > &Rat::one() && b > &Rat::one() => {
            let total = |k: &Rat| k.checked_div(&k.checked_sub(&Rat::one()).ok()?).ok();
            (
                T::Geometric,
                true,
                Some(rat_expr(&total(a)?.checked_add(&total(b)?).ok()?)),
            )
        }
        _ if m < 1 => return None,
        Tail::RootPower(k) if k.is_positive() => (T::NthTermDivergence, false, None),
        Tail::Euler(k) if k.is_positive() && k.is_integer() => {
            (T::RootTest, k > &Rat::from_i64(2), None)
        }
        Tail::ShiftedExp(a, k, b)
            if a.is_positive()
                && k > &Rat::one()
                && m <= 64
                && k.checked_pow(i32::try_from(m).ok()?)
                    .ok()?
                    .checked_add(b)
                    .ok()?
                    .is_positive() =>
        {
            (T::LimitComparison, true, None)
        }
        Tail::Power(p, t)
            if t.is_positive()
                && p.leading_coeff()?.is_one()
                && p.coeffs().iter().all(|c| !c.is_negative()) =>
        {
            let d = Rat::from_i64(i64::try_from(p.degree()?).ok()?);
            (
                T::LimitComparison,
                t.checked_mul(&d).ok()? > Rat::one(),
                None,
            )
        }
        Tail::Weighted(_, p)
            if p.degree()? > 0
                && p.leading_coeff()?.is_one()
                && p.coeffs().iter().all(|c| !c.is_negative()) =>
        {
            (T::LimitComparison, p.degree()? > 1, None)
        }
        Tail::SqrtDifference | Tail::LogDifference if m == 1 => (T::Telescoping, false, None),
        _ => return None,
    })
}
