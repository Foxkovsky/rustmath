//! Textbook step assembly for function analysis: intercepts, derivatives, summary.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FunctionAnalysis, Obligation, RelOp, StepDetail,
    StepKind, SymbolId,
};

use super::kernels::{KernelOutcome, KernelStep};
use super::m4_complex_steps::assemble;
use super::m4_series_conic_steps::derivative_detail;

/// Builds the three-step chain: domain/intercepts, derivatives, property summary.
pub(super) fn build_outcome(
    problem: &Expr,
    function: &Expr,
    var: &SymbolId,
    result: FunctionAnalysis,
) -> Option<KernelOutcome> {
    let obligation = identity_obligation(problem);
    let mut steps = Vec::new();
    let intercepts = intercept_lines(&result);
    if !intercepts.is_empty() {
        steps.push(conclusion_step(
            problem.clone(),
            obligation.clone(),
            Some(StepDetail::Calculations(intercepts)),
            "func_domain_intercepts",
        ));
    }
    if let Some(detail) = derivative_detail(function, var) {
        steps.push(conclusion_step(
            problem.clone(),
            obligation,
            Some(detail),
            "func_deriv_extrema",
        ));
    }
    steps.push(conclusion_step(
        problem.clone(),
        Obligation::FunctionAnalysisCheck,
        None,
        "func_analyze_properties",
    ));
    assemble(steps, Some(Answer::FunctionAnalysis(result)))
}

fn identity_obligation(problem: &Expr) -> Obligation {
    if matches!(problem, Expr::Rel(RelOp::Eq, _, _)) {
        Obligation::EqAddSub
    } else {
        Obligation::ExprIdentity
    }
}

fn conclusion_step(
    after: Expr,
    obligation: Obligation,
    detail: Option<StepDetail>,
    rule: &'static str,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

/// Intercept lines: `f_0 = f(0)` plus up to three `x_k = root_k` rows.
///
/// These bindings are informative: the terminal `FunctionAnalysisCheck` step
/// recomputes every intercept from the original problem.
fn intercept_lines(result: &FunctionAnalysis) -> Vec<CalcLine> {
    let mut lines = Vec::new();
    if let Some(intercept) = &result.y_intercept {
        lines.push(chain_line("f_0", intercept));
    }
    for (index, root) in result.x_intercepts.iter().take(6).enumerate() {
        lines.push(chain_line(&format!("x_{}", index + 1), root));
    }
    lines
}

fn chain_line(name: &str, value: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(SymbolId::new(name))),
        var: None,
        formula: None,
        chain: vec![value.clone()],
        confidence: Confidence::Proved,
    }
}
