//! Verified intermediate steps for exact trigonometric evaluation and
//! inequality boundary angles: table-angle substitution, inverse-trig
//! outcomes and periodic boundary lines.

use crate::ast::{
    Answer, AssignRole, CalcKind, CalcLine, Confidence, Expr, FuncKind, Obligation, StepDetail,
    StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::poly_extract::rat_expr;

fn is_table_kind(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
            | FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan
            | FuncKind::Acot
    )
}

/// Replaces every constant table-angle function leaf by its exact value.
pub(crate) fn substitute_table_leaves(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    let mut changed = false;
    let substituted = substitute_walk(expr, &mut changed)?;
    Ok(changed.then_some(substituted))
}

fn substitute_walk(expr: &Expr, changed: &mut bool) -> Result<Expr, Unsupported> {
    match expr {
        Expr::Func(kind, args) if is_table_kind(*kind) && expr.free_symbols().is_empty() => {
            let rebuilt = Expr::func(*kind, walk_all(args, changed)?);
            let folded = canon(&rebuilt)?;
            if folded == rebuilt {
                Ok(rebuilt)
            } else {
                *changed = true;
                Ok(folded)
            }
        }
        Expr::Add(items) => Ok(Expr::add(walk_all(items, changed)?)),
        Expr::Mul(items) => Ok(Expr::mul(walk_all(items, changed)?)),
        Expr::Pow(base, exponent) => Ok(Expr::pow(
            substitute_walk(base, changed)?,
            substitute_walk(exponent, changed)?,
        )),
        Expr::Func(kind, args) => Ok(Expr::func(*kind, walk_all(args, changed)?)),
        other => Ok(other.clone()),
    }
}

fn walk_all(items: &[Expr], changed: &mut bool) -> Result<Vec<Expr>, Unsupported> {
    items
        .iter()
        .map(|item| substitute_walk(item, changed))
        .collect()
}

/// Builds the two-step `current -> substituted -> canonical` evaluation.
pub(crate) fn evaluation_outcome(
    current: &Expr,
    canonical: &Expr,
    second_rule: &'static str,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(substituted) = substitute_table_leaves(current)? else {
        return Ok(None);
    };
    if same_visible(current, &substituted)
        || same_visible(&substituted, canonical)
        || crate::verify::is_no_op(current, &substituted)
        || crate::verify::is_no_op(&substituted, canonical)
    {
        return Ok(None);
    }
    let first = trig_step(
        substituted,
        Some("trig_eval_special_angles"),
        Obligation::TrigIdentity,
    );
    let mut second = trig_step(
        canonical.clone(),
        Some(second_rule),
        Obligation::TrigIdentity,
    );
    second.detail = super::eval_chain::fraction_sum(&first.after, canonical);
    Ok(Some(KernelOutcome {
        step: first,
        answer: Some(Answer::Expr(canonical.clone())),
        guards: Vec::new(),
        extra_steps: vec![(Some(second_rule), second)],
    }))
}

/// Builds the inverse-trig simplification with its table-value step, if any.
pub(crate) fn inverse_evaluation_outcome(
    current: &Expr,
    intermediate: Expr,
    rule: &'static str,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let simplified = crate::canon::canon_expand(&intermediate)?;
    if simplified == *current {
        return Ok(None);
    }
    if !same_visible(&intermediate, &simplified) {
        let first = trig_step(intermediate, Some(rule), Obligation::TrigIdentity);
        let second = trig_step(
            simplified.clone(),
            Some("kernel_trig_evaluate"),
            Obligation::TrigIdentity,
        );
        return Ok(Some(KernelOutcome {
            step: first,
            answer: Some(Answer::Expr(simplified)),
            guards: Vec::new(),
            extra_steps: vec![(Some("kernel_trig_evaluate"), second)],
        }));
    }
    if let Some(outcome) = evaluation_outcome(current, &simplified, "kernel_trig_evaluate")? {
        return Ok(Some(outcome));
    }
    Ok(Some(KernelOutcome {
        step: trig_step(simplified.clone(), Some(rule), Obligation::TrigIdentity),
        answer: Some(Answer::Expr(simplified)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn same_visible(left: &Expr, right: &Expr) -> bool {
    left == right
        || crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

fn trig_step(after: Expr, rule: Option<&'static str>, obligation: Obligation) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule,
        detail: None,
        substeps: Vec::new(),
    }
}

/// One inline chain with an explicit, possibly non-symbol, left-hand side.
pub(super) fn chain_line(lhs: Expr, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(lhs),
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

pub(super) fn expr_chain(lhs: SymbolId, chain: Vec<Expr>) -> CalcLine {
    chain_line(Expr::Symbol(lhs), chain)
}

/// Named sub-expression binding, e.g. the `t = cos(x)` substitution.
pub(super) fn assignment(lhs: SymbolId, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::Assign {
            role: AssignRole::SubExpr,
        },
        lhs: Some(Expr::Symbol(lhs)),
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

/// Keeps the inverse call in front of the principal angle only when the
/// independent trig checker resolves it; zero and negative-cotangent inputs
/// are outside its inverse table, so they show the angle alone.
pub(super) fn inverse_chain(
    func: FuncKind,
    value: &QuadSurd,
    inverse: Expr,
    alpha: Expr,
) -> Result<Vec<Expr>, Unsupported> {
    let negative_cot =
        func == FuncKind::Cot && value.sign_real().ok() == Some(core::cmp::Ordering::Less);
    if value.is_zero() || negative_cot {
        return Ok(vec![alpha]);
    }
    calc_chain(inverse, alpha)
}

pub(super) fn inverse_kind(func: FuncKind) -> FuncKind {
    match func {
        FuncKind::Cos => FuncKind::Acos,
        FuncKind::Tan => FuncKind::Atan,
        FuncKind::Cot => FuncKind::Acot,
        _ => FuncKind::Asin,
    }
}

pub(super) fn detail_symbol(base: &str, current: &Expr) -> SymbolId {
    let used = current.free_symbols();
    let mut name = base.to_owned();
    while used.contains(&SymbolId::new(&name)) {
        name.push('1');
    }
    SymbolId::new(&name)
}

/// Keeps a two-element chain only when both forms canonically agree and visually differ.
pub(super) fn calc_chain(start: Expr, end: Expr) -> Result<Vec<Expr>, Unsupported> {
    if same_visible(&start, &end) {
        return Ok(vec![end]);
    }
    Ok(if canon(&start)? == canon(&end)? {
        vec![start, end]
    } else {
        vec![end]
    })
}

pub(super) fn conclusion_step(
    current: &Expr,
    rule: &'static str,
    obligation: Obligation,
    lines: Vec<CalcLine>,
) -> KernelStep {
    KernelStep {
        after: current.clone(),
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    }
}

pub(super) fn final_step(current: &Expr, obligation: Obligation) -> KernelStep {
    KernelStep {
        after: current.clone(),
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: None,
        detail: None,
        substeps: Vec::new(),
    }
}

/// Builds the boundary-angle step for one trigonometric inequality.
pub(crate) fn inequality_step(
    current: &Expr,
    bounds: &[super::m3_trig_ineq::Bound],
    k: &Rat,
) -> Result<Option<KernelStep>, Unsupported> {
    let Some(first) = bounds.first() else {
        return Ok(None);
    };
    let mut lines = Vec::new();
    for (idx, bound) in bounds.iter().take(2).enumerate() {
        let base = idx * 2;
        lines.push(expr_chain(
            detail_symbol(&format!("u_{}", base + 1), current),
            vec![bound.lower.clone()],
        ));
        lines.push(expr_chain(
            detail_symbol(&format!("u_{}", base + 2), current),
            vec![bound.upper.clone()],
        ));
    }
    lines.push(expr_chain(
        detail_symbol("T", current),
        vec![first.period.clone()],
    ));
    if !k.is_one()
        && let Some(period_scale) = Rat::one().checked_div(&k.abs()).ok()
    {
        let scaled = canon(&Expr::mul(vec![
            first.period.clone(),
            rat_expr(&period_scale),
        ]))?;
        lines.push(expr_chain(
            detail_symbol("T_1", current),
            calc_chain(
                Expr::mul(vec![first.period.clone(), rat_expr(&period_scale)]),
                scaled,
            )?,
        ));
    }
    Ok(Some(conclusion_step(
        current,
        "trig_ineq_boundary_angles",
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        lines,
    )))
}

/// Terminal inequality step carrying the periodic interval answer.
pub(crate) fn inequality_final(current: &Expr) -> KernelStep {
    final_step(current, Obligation::TrigInequalityProof)
}

pub(super) fn two_pi() -> Expr {
    Expr::mul(vec![
        Expr::int(2),
        Expr::constant(crate::ast::MathConst::Pi),
    ])
}

/// Period of the first family, defaulting to a full turn.
pub(super) fn first_period(families: &[(Expr, Expr)]) -> Expr {
    families
        .first()
        .map(|(_, period)| period.clone())
        .unwrap_or_else(two_pi)
}

pub(super) fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}
