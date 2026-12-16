//! Gradient vector of a multivariable expression.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, Step, StepDetail, SymbolId,
    Unsupported,
};
use crate::canon::canon;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};

/// Builds the column gradient `[df/dx, df/dy, ...]` of `grad(f, x, y, ...)`.
pub(crate) fn build(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Func(FuncKind::Grad, args) = current else {
        return Ok(None);
    };
    let Some(function) = args.first() else {
        return Err(Unsupported::OutOfScope("gradient_arity"));
    };
    let mut vars = Vec::new();
    for arg in &args[1..] {
        let Expr::Symbol(name) = arg else {
            return Err(Unsupported::OutOfScope("gradient_requires_variables"));
        };
        vars.push(name.clone());
    }
    if vars.is_empty() {
        return Err(Unsupported::OutOfScope("gradient_arity"));
    }
    let mut rows = Vec::with_capacity(vars.len());
    let mut lines = Vec::with_capacity(vars.len());
    let mut guards = Vec::new();
    super::m3_trig_fallback::collect_eval_guards(function, &mut guards);
    for var in &vars {
        let (raw, deriv_guards) = deriv_rules::differentiate(function, var)?;
        for guard in deriv_guards {
            if !guards.contains(&guard) {
                guards.push(guard);
            }
        }
        let partial = canon(&raw)?;
        super::deriv::structural_guards(&partial, &mut guards);
        super::m3_trig_fallback::collect_eval_guards(&partial, &mut guards);
        let expanded = trace_intermediate(function, var, &partial, &raw);
        lines.push(partial_line(function, var, &partial, expanded.as_ref()));
        rows.push(vec![partial]);
    }
    let matrix = Expr::matrix(rows);
    let step = KernelStep {
        after: matrix.clone(),
        obligation: Obligation::GradientCheck,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::GradientCheck),
        rule: None,
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    };
    Ok(Some(KernelOutcome {
        step,
        answer: Some(Answer::Expr(matrix)),
        guards,
        extra_steps: Vec::new(),
    }))
}

fn partial_line(
    function: &Expr,
    var: &SymbolId,
    partial: &Expr,
    expanded: Option<&Expr>,
) -> CalcLine {
    let mut chain = Vec::with_capacity(2);
    if let Some(expanded) = expanded {
        chain.push(expanded.clone());
    }
    chain.push(partial.clone());
    CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(function.clone(), Some(var.clone()), 1)),
        chain,
        confidence: Confidence::Proved,
    }
}

/// Returns the last closed rule-expansion step before the simplified partial.
fn trace_intermediate(function: &Expr, var: &SymbolId, partial: &Expr, raw: &Expr) -> Option<Expr> {
    let outcome = super::m3_deriv::build(function, var, 1).ok()?;
    let rule = outcome.step.rule;
    if matches!(rule, Some("deriv_sum")) {
        return None;
    }
    let closed = std::iter::once(&outcome.step)
        .chain(outcome.extra_steps.iter().map(|(_, step)| step))
        .filter(|step| step.obligation == Obligation::DerivStep)
        .map(|step| step.after.clone())
        .rfind(|after| !contains_deriv(after) && is_visible_intermediate(after, partial));
    closed.or_else(|| match rule {
        Some("deriv_product" | "deriv_quotient" | "deriv_chain" | "deriv_table") => {
            is_visible_intermediate(raw, partial).then(|| raw.clone())
        }
        _ => None,
    })
}

fn is_visible_intermediate(candidate: &Expr, partial: &Expr) -> bool {
    candidate != partial
        && !crate::verify::is_no_op(candidate, partial)
        && crate::display_ast::expr_to_display(candidate)
            != crate::display_ast::expr_to_display(partial)
        && crate::verify::calc_chain_equiv(candidate, partial)
}

fn contains_deriv(expr: &Expr) -> bool {
    matches!(expr, Expr::Deriv { .. }) || expr.any_child(contains_deriv)
}
