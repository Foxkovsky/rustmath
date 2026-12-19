//! Independent verification of convergence witnesses and their displayed calculations.
use super::m4_support::int_value;
use super::numeric_eval::rat_expr;
use super::obligations::VerificationContext;
use super::series_convergence::Check;
use super::series_verify::SumParts;
use crate::ast::{
    BaseSet, CalcKind, Confidence, ConvergenceVerdict, Expr, FuncKind, SeriesConvergence,
    SeriesTestKind, Step, StepDetail, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
#[path = "series_tail.rs"]
mod tail;

pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    parts: &SumParts,
    step: &Step,
    series: &SeriesConvergence,
) -> Option<Check> {
    if step.detail.is_some()
        && let Some(valid) = tail::check(parts, step, series)
    {
        return Some(proved(
            ctx,
            valid && series.radius.is_none() && series.interval.is_none(),
        ));
    }
    let valid = match series.test {
        SeriesTestKind::Telescoping => factorial_sum(parts, step, series),
        SeriesTestKind::RatioTest | SeriesTestKind::RootTest if step.detail.is_some() => {
            super::series_growth::check(parts, step, series)
        }
        SeriesTestKind::IntegralTest => super::series_comparison::check(parts, step, series),
        SeriesTestKind::LimitComparison if step.detail.is_some() => {
            super::series_comparison::check(parts, step, series)
        }
        _ => return None,
    };
    Some(proved(
        ctx,
        series.radius.is_none() && series.interval.is_none() && valid == Some(true),
    ))
}

pub(super) fn proved(ctx: &VerificationContext<'_>, valid: bool) -> Check {
    (ctx.active_domain.base_set == BaseSet::Real && valid)
        .then_some(Confidence::Proved)
        .ok_or(VerifyFailure::SeriesMismatch)
}

pub(super) fn rows(step: &Step, first: &[(&str, Expr)], last: &[(&str, Expr)]) -> bool {
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return false;
    };
    if step.after != step.before || !step.args.is_empty() {
        return false;
    }
    let expected = match step.rule.as_str() {
        "kernel_sum_telescope_partial_fractions"
        | "int_substitution"
        | "limit_infinity"
        | "kernel_series_find_radius" => first,
        "kernel_sum_telescope_cancel" | "series_convergence_test" | "series_power_radius" => last,
        _ => return false,
    };
    lines.len() == expected.len()
        && lines.iter().zip(expected).all(|(line, (label, value))| {
            line.kind == CalcKind::ExprChain
                && line.confidence == Confidence::Proved
                && line.lhs == Some(Expr::sym(label))
                && line.chain.as_slice() == core::slice::from_ref(value)
                && line.formula.is_none()
                && line.var.is_none()
        })
}

fn factorial_sum(parts: &SumParts, step: &Step, answer: &SeriesConvergence) -> Option<bool> {
    let lower = int_value(&parts.lower)?;
    if !(0..=128).contains(&lower) {
        return None;
    }
    let Expr::Mul(items) = &parts.body else {
        return None;
    };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let n = Expr::Symbol(parts.var.clone());
    let reciprocal = if *a == n {
        b
    } else if *b == n {
        a
    } else {
        return None;
    };
    let Expr::Pow(denom, power) = reciprocal else {
        return None;
    };
    let Expr::Func(FuncKind::Factorial, args) = denom.as_ref() else {
        return None;
    };
    if int_value(power) != Some(-1) || args.len() != 1 {
        return None;
    }
    let poly = UniPoly::from_expr(&args[0], &parts.var).ok()??;
    // (n+1)! is defined and nonzero throughout the sum, with 1/(N+1)! tending to zero.
    if poly.degree() != Some(1) || !poly.coeff(1).is_one() || !poly.coeff(0).is_one() {
        return None;
    }
    let sum =
        rat_expr(&(1..=lower).try_fold(Rat::one(), |s, k| s.checked_div(&Rat::from_i64(k)).ok())?);
    let inv = |arg| Expr::pow(Expr::func(FuncKind::Factorial, vec![arg]), Expr::int(-1));
    let partial = |head, t| {
        Expr::add(vec![
            head,
            Expr::mul(vec![Expr::int(-1), inv(Expr::add(vec![t, Expr::int(1)]))]),
        ])
    };
    Some(
        answer.verdict == ConvergenceVerdict::ConvergesAbsolutely
            && answer.sum.as_ref() == Some(&sum)
            && rows(
                step,
                &[("a_n", partial(inv(n.clone()), n))],
                &[("S_N", partial(sum.clone(), Expr::sym("N"))), ("S", sum)],
            ),
    )
}
