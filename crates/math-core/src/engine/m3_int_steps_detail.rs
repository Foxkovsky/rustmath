//! By-parts choice and partial-fraction evidence for M3 indefinite integrals.
//!
//! Each builder keeps the `u`, `dv`, `du`, `v` split (or the coefficient
//! system) directly next to the rewrite instead of jumping to the answer.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, AssignRole, CalcKind, CalcLine, Confidence, Domain, Expr, MethodId, Obligation, RuleId,
    Step, StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};

use super::kernels::KernelStep;
use super::m3_int_steps::{PartsKind, final_step, occurs, step};
use super::{integrate, integrate_expand, integrate_frac, integrate_parts};

/// Textbook intermediates for one by-parts or partial-fraction solve.
pub(crate) fn parts_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let Some(trace) = super::m3_int_steps::parts_trace(body, var)? else {
        if let Some(expanded) = integrate_expand::expand_for_integration(body, var)? {
            return Ok(vec![
                step(
                    Expr::integral(expanded.clone(), Some(var.clone()), None),
                    Obligation::IntegralStep { subst: None },
                    "integrate_linearity",
                    vec![expanded],
                    None,
                ),
                final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
            ]);
        }
        return Ok(Vec::new());
    };
    Ok(match trace.kind {
        PartsKind::Standard(plan) => standard_steps(body, var, antiderivative, &plan),
        PartsKind::Cyclic { expansion } => vec![
            step(
                expansion,
                Obligation::IntegralStep { subst: None },
                "integrate_parts_apply",
                Vec::new(),
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
        PartsKind::Rewrite { rewritten } => vec![
            step(
                Expr::integral(rewritten.clone(), Some(var.clone()), None),
                Obligation::IntegralStep { subst: None },
                "integrate_trig_rewrite",
                vec![rewritten],
                None,
            ),
            final_step(antiderivative.clone(), "integrate_by_parts", Vec::new()),
        ],
    })
}

/// LIATE choice, expansion and terminal answer for a standard by-parts solve.
fn standard_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
    plan: &integrate_parts::Plan,
) -> Vec<KernelStep> {
    let mut steps = Vec::with_capacity(3);
    if let Some(choose) = parts_choose(body, var, plan) {
        steps.push(choose);
    }
    steps.push(step(
        plan.expansion.clone(),
        Obligation::IntegralStep { subst: None },
        "integrate_parts_apply",
        vec![
            plan.u.clone(),
            plan.dv.clone(),
            plan.v.clone(),
            plan.du.clone(),
        ],
        Some(StepDetail::SubProof(Box::new(remainder_proof(
            plan.product.clone(),
            plan.tail.clone(),
            var,
        )))),
    ));
    steps.push(final_step(
        antiderivative.clone(),
        "integrate_by_parts",
        Vec::new(),
    ));
    steps
}

/// `u`, `du/dx` and `v` evidence shown before the by-parts expansion.
fn parts_choose(body: &Expr, var: &SymbolId, plan: &integrate_parts::Plan) -> Option<KernelStep> {
    if !occurs(body, &plan.u) {
        return None;
    }
    let mut lines = Vec::with_capacity(3);
    if let Some(line) = assign_subexpr(body, var, plan) {
        lines.push(line);
    }
    lines.push(CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(plan.u.clone(), Some(var.clone()), 1)),
        chain: vec![plan.du.clone()],
        confidence: Confidence::Proved,
    });
    lines.push(CalcLine {
        kind: CalcKind::Antideriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::integral(plan.dv.clone(), Some(var.clone()), None)),
        chain: vec![plan.v.clone()],
        confidence: Confidence::Proved,
    });
    Some(KernelStep {
        after: Expr::integral(body.clone(), Some(var.clone()), None),
        obligation: Obligation::IntegralStep { subst: None },
        args: vec![
            plan.u.clone(),
            plan.dv.clone(),
            plan.v.clone(),
            plan.du.clone(),
        ],
        kind: crate::ast::StepKind::Conclusion,
        rule: Some("integrate_parts_choose"),
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    })
}

/// `u = ...` line, skipped when the textbook `u` name is already taken.
fn assign_subexpr(body: &Expr, var: &SymbolId, plan: &integrate_parts::Plan) -> Option<CalcLine> {
    let name = SymbolId::new("u");
    if *var == name || body.free_symbols().contains(&name) {
        return None;
    }
    Some(CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::SubExpr,
        },
        lhs: Some(Expr::Symbol(name)),
        var: None,
        formula: None,
        chain: vec![plan.u.clone()],
        confidence: Confidence::Proved,
    })
}

fn remainder_proof(integrand: Expr, antiderivative: Expr, var: &SymbolId) -> SubProof {
    let problem = Expr::integral(integrand, Some(var.clone()), None);
    let step = Step::conclusion(
        RuleId::new("integrate_by_parts"),
        problem.clone(),
        antiderivative.clone(),
        Obligation::AntiderivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::IntegralRemainder,
        problem,
        method: MethodId::IntegralByParts,
        target_vars: vec![var.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer: integrate::antiderivative_answer(antiderivative, var.clone()),
        confidence: Confidence::Proved,
    }
}

/// Partial-fraction rewrite plus its coefficient system evidence.
pub(crate) fn fraction_steps(
    body: &Expr,
    var: &SymbolId,
    antiderivative: &Expr,
) -> Result<Vec<KernelStep>, Unsupported> {
    let Some(trace) = integrate_frac::trace(body, var)? else {
        return Ok(Vec::new());
    };
    if same_visible(body, &trace.integrand) {
        return Ok(Vec::new());
    }
    let detail = trace
        .system
        .map(|(problem, answer)| StepDetail::SubProof(Box::new(fraction_proof(problem, answer))));
    Ok(vec![
        step(
            Expr::integral(trace.integrand.clone(), Some(var.clone()), None),
            Obligation::IntegralStep { subst: None },
            "integrate_partial_decomp",
            vec![body.clone(), trace.integrand],
            detail,
        ),
        final_step(
            antiderivative.clone(),
            "integrate_partial_fractions",
            vec![body.clone()],
        ),
    ])
}

/// Visible equality, so a decomposition that restates the integrand is skipped.
fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

fn fraction_proof(problem: Expr, answer: Answer) -> SubProof {
    let target_vars = match &answer {
        Answer::SystemSolution { assignments, .. } => assignments.keys().cloned().collect(),
        _ => Vec::new(),
    };
    let step = Step::conclusion(
        RuleId::new("integrate_partial_decomp"),
        problem.clone(),
        problem.clone(),
        Obligation::SystemSubstitution,
        Confidence::Proved,
        Vec::new(),
    );
    SubProof {
        role: SubProofRole::PartialFracSystem,
        problem,
        method: MethodId::IntegralPartialFractions,
        target_vars,
        domain: Domain::real(),
        steps: vec![step],
        answer,
        confidence: Confidence::Proved,
    }
}
