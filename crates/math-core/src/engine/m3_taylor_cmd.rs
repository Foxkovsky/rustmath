//! Standalone Taylor and Maclaurin polynomial expansion.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Domain, Expr, FuncKind, Obligation, RuleId, Step,
    StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};
use super::taylor::{MAX_TAYLOR_ORDER, series_at};

/// Keeps the rendered inline calculation block compact.
const MAX_CALC_LINES: usize = 6;

/// Expands `taylor(f, x, x0, n)` into its exact Taylor polynomial.
pub(crate) fn build(current: &Expr) -> Result<KernelOutcome, Unsupported> {
    let Expr::Func(FuncKind::Taylor, args) = current else {
        return Err(Unsupported::OutOfScope("taylor_requires_function"));
    };
    let [function, Expr::Symbol(var), point, Expr::Int(order)] = args.as_slice() else {
        return Err(Unsupported::OutOfScope(
            "taylor_requires_function_variable_order",
        ));
    };
    let order = usize::try_from(
        order
            .to_i64()
            .filter(|value| *value >= 0)
            .ok_or(Unsupported::OutOfScope("taylor_order_budget"))?,
    )
    .map_err(|_| Unsupported::OutOfScope("taylor_order_budget"))?;
    if order > MAX_TAYLOR_ORDER {
        return Err(Unsupported::OutOfScope("taylor_order_budget"));
    }
    let center_expr = canon(point)?;
    let center =
        as_rat(&center_expr).ok_or(Unsupported::OutOfScope("taylor_center_not_constant"))?;
    // Formal polynomial arithmetic can otherwise erase a hole at the expansion point.
    canon(&super::limits_helpers::substitute(
        function,
        var,
        &center_expr,
    ))?;
    let coefficients = series_at(function, var, &center, order)
        .ok_or(Unsupported::OutOfScope("taylor_expansion_not_supported"))?;
    let polynomial = polynomial(var, &center, &coefficients)?;
    let step = KernelStep {
        after: polynomial.clone(),
        obligation: Obligation::TaylorCheck,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::TaylorCheck),
        rule: None,
        detail: Some(StepDetail::Calculations(coefficient_table(
            function,
            var,
            &coefficients,
        ))),
        substeps: Vec::new(),
    };
    Ok(KernelOutcome {
        step,
        answer: Some(Answer::Expr(polynomial)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    })
}

fn polynomial(var: &SymbolId, center: &Rat, coefficients: &[Expr]) -> Result<Expr, Unsupported> {
    let shift = Expr::add(vec![
        Expr::sym(var.as_str()),
        Expr::mul(vec![Expr::int(-1), rat_expr(center)]),
    ]);
    let mut terms = Vec::with_capacity(coefficients.len());
    for (index, coefficient) in coefficients.iter().enumerate() {
        let term = if index == 0 {
            coefficient.clone()
        } else {
            Expr::mul(vec![
                coefficient.clone(),
                Expr::pow(
                    shift.clone(),
                    Expr::int(
                        i64::try_from(index)
                            .map_err(|_| Unsupported::OutOfScope("taylor_order_budget"))?,
                    ),
                ),
            ])
        };
        terms.push(term);
    }
    canon(&Expr::add(terms))
}

fn coefficient_table(function: &Expr, var: &SymbolId, coefficients: &[Expr]) -> Vec<CalcLine> {
    let mut rows = coefficient_rows(var, coefficients);
    let order = coefficients.len().saturating_sub(1);
    let room = MAX_CALC_LINES.saturating_sub(rows.len());
    // Keep a representative derivative alongside a full six-coefficient table.
    let room = if rows.len() == MAX_CALC_LINES {
        1
    } else {
        room
    };
    let mut lines = derivative_rows(function, var, order.min(room));
    lines.append(&mut rows);
    lines
}

/// Emits verified symbolic derivatives `f'(x), f''(x), ...` behind the coefficients.
fn derivative_rows(function: &Expr, var: &SymbolId, count: usize) -> Vec<CalcLine> {
    let mut rows = Vec::with_capacity(count);
    let mut current = function.clone();
    for k in 1..=count {
        let Ok((raw, _)) = deriv_rules::differentiate(&current, var) else {
            break;
        };
        let Ok(order) = u8::try_from(k) else {
            break;
        };
        let formula = Expr::deriv(function.clone(), Some(var.clone()), order);
        let chosen = match canon(&raw).ok() {
            Some(next) if derivative_verified(&formula, var, &next) => next,
            _ if raw.node_count() <= 128 && derivative_verified(&formula, var, &raw) => raw.clone(),
            _ => break,
        };
        rows.push(CalcLine {
            kind: CalcKind::Deriv,
            lhs: None,
            var: Some(var.clone()),
            formula: Some(formula),
            chain: vec![chosen.clone()],
            confidence: Confidence::Proved,
        });
        current = chosen;
    }
    rows
}

fn derivative_verified(formula: &Expr, var: &SymbolId, candidate: &Expr) -> bool {
    let domain = Domain::real();
    let ctx = crate::verify::VerificationContext::new(formula, Some(var), &[], &domain, None);
    let step = Step::transform(
        RuleId::new("detail"),
        formula.clone(),
        candidate.clone(),
        Obligation::DerivativeCheck,
        Confidence::Proved,
        vec![candidate.clone()],
    );
    let report = crate::verify::verify_step(&ctx, &step, 0);
    report.failure.is_none() && report.confidence == Some(Confidence::Proved)
}

fn coefficient_rows(var: &SymbolId, coefficients: &[Expr]) -> Vec<CalcLine> {
    coefficients
        .iter()
        .enumerate()
        .map(|(index, coefficient)| {
            let mut chain = Vec::new();
            if index >= 2
                && *coefficient != Expr::int(0)
                && let Ok(n) = i64::try_from(index)
            {
                let fact = (1..=n).product::<i64>();
                if let Ok(deriv_val) = canon(&Expr::mul(vec![coefficient.clone(), Expr::int(fact)]))
                    && as_rat(&deriv_val).is_some()
                {
                    let ratio = Expr::mul(vec![
                        deriv_val,
                        Expr::pow(
                            Expr::func(FuncKind::Factorial, vec![Expr::int(n)]),
                            Expr::int(-1),
                        ),
                    ]);
                    chain.push(ratio);
                }
            }
            chain.push(coefficient.clone());
            CalcLine {
                kind: CalcKind::ExprChain,
                lhs: Some(Expr::Symbol(SymbolId::new(format!("c_{index}")))),
                var: Some(var.clone()),
                formula: None,
                chain,
                confidence: Confidence::Proved,
            }
        })
        .collect()
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
