//! Convergence proofs with an explicit test quantity and its exact value.
use super::kernels::KernelOutcome;
use super::limits_helpers::rat_expr;
use super::m4_series_conic_steps::conclusion;
use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, ConvergenceVerdict, Expr, FuncKind, Obligation,
    SeriesCheckKind, SeriesConvergence, SeriesTestKind, StepDetail, SymbolId,
};
use crate::canon::canon;
use crate::num::{Int, Rat};

type Rows = Vec<(&'static str, Expr)>;
#[path = "series_tail.rs"]
mod tail;

pub(super) fn solve(node: &Expr, body: &Expr, var: &SymbolId, lower: i64) -> Option<KernelOutcome> {
    if let Some(out) = tail::solve(node, body, var, lower) {
        return Some(out);
    }
    let term = canon(body).ok()?;
    factorial_sum(node, &term, var, lower)
        .or_else(|| super::series_comparison::solve(node, body, var, lower))
}

fn factorial_sum(node: &Expr, body: &Expr, var: &SymbolId, lower: i64) -> Option<KernelOutcome> {
    let n = Expr::Symbol(var.clone());
    let tail = |x: Expr| Expr::pow(Expr::func(FuncKind::Factorial, vec![x]), Expr::int(-1));
    let next = tail(Expr::add(vec![n.clone(), Expr::int(1)]));
    if !(0..=128).contains(&lower)
        || body != &canon(&Expr::mul(vec![n.clone(), next.clone()])).ok()?
    {
        return None;
    }
    let sum = rat_expr(
        &Rat::from_int(Int::factorial(u32::try_from(lower).ok()?).ok()?)
            .checked_recip()
            .ok()?,
    );
    let diff = |x: Expr, y: Expr| Expr::add(vec![x, Expr::mul(vec![Expr::int(-1), y])]);
    let first = vec![("a_n", diff(tail(n), next))];
    let last = vec![
        (
            "S_N",
            diff(
                sum.clone(),
                tail(Expr::add(vec![Expr::sym("N"), Expr::int(1)])),
            ),
        ),
        ("S", sum.clone()),
    ];
    trace(
        node,
        answer(SeriesTestKind::Telescoping, true, Some(sum)),
        "kernel_sum_telescope_partial_fractions",
        first,
        "kernel_sum_telescope_cancel",
        last,
    )
}

pub(super) fn answer(
    test: SeriesTestKind,
    converges: bool,
    sum: Option<Expr>,
) -> SeriesConvergence {
    let verdict = if converges {
        ConvergenceVerdict::ConvergesAbsolutely
    } else {
        ConvergenceVerdict::Diverges
    };
    SeriesConvergence {
        verdict,
        test,
        radius: None,
        interval: None,
        sum,
    }
}

pub(super) fn trace(
    node: &Expr,
    answer: SeriesConvergence,
    setup: &'static str,
    first: Rows,
    conclude: &'static str,
    last: Rows,
) -> Option<KernelOutcome> {
    let kind = if answer.radius.is_some() {
        SeriesCheckKind::PowerRadiusAndInterval
    } else {
        SeriesCheckKind::ConvergenceTest
    };
    let step = |rows: Rows, rule| {
        let detail = StepDetail::Calculations(
            rows.into_iter()
                .map(|(name, value)| CalcLine {
                    kind: CalcKind::ExprChain,
                    lhs: Some(Expr::sym(name)),
                    var: None,
                    formula: None,
                    chain: vec![value],
                    confidence: Confidence::Proved,
                })
                .collect(),
        );
        conclusion(
            node.clone(),
            Obligation::SeriesCheck { kind },
            Some(detail),
            rule,
        )
    };
    super::m4_complex_steps::assemble(
        vec![step(first, setup), step(last, conclude)],
        Some(Answer::Series(answer)),
    )
}

// Polynomial extraction erases the excluded zeros of u^0 outside the sampled prefix.
pub(super) fn undefined_on_tail(expr: &Expr, var: &SymbolId, lower: i64) -> bool {
    if let Expr::Func(FuncKind::Factorial, args) = expr {
        let [arg] = args.as_slice() else {
            return true;
        };
        let Ok(Some(poly)) = crate::poly::unipoly::UniPoly::from_expr(arg, var) else {
            return true;
        };
        if poly.degree().unwrap_or(0) > 1
            || !poly.coeff(1).is_integer()
            || poly.coeff(1).is_negative()
            || !poly
                .eval_rat(&Rat::from_i64(lower))
                .is_ok_and(|v| v.is_integer() && !v.is_negative())
        {
            return true;
        }
    }
    if let Expr::Pow(base, exp) = expr
        && super::series_conv::int_value(exp) == Some(0)
    {
        let tail = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(lower)]);
        let shifted = super::limits_helpers::substitute(base, var, &tail);
        let Ok(Some(poly)) = crate::poly::unipoly::UniPoly::from_expr(&shifted, var) else {
            return true;
        };
        if poly.coeff(0).is_zero()
            || (poly.coeffs().iter().any(Rat::is_positive)
                && poly.coeffs().iter().any(Rat::is_negative))
        {
            return true;
        }
    }
    expr.any_child(|child| undefined_on_tail(child, var, lower))
}
