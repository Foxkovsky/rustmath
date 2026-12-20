#![forbid(unsafe_code)]
//! Leibniz integral rule differentiation:
//! `d/dx \int_{h(x)}^{g(x)} f(t) dt = f(g(x)) * g'(x) - f(h(x)) * h'(x)`.

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Expr, MathConst, Obligation, StepDetail,
    StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;

use super::deriv_rules;
use super::kernels::{KernelOutcome, KernelStep};

const MAX_SUBST_DEPTH: usize = 64;
const MAX_SUBST_NODES: usize = 4096;

/// True when `body` is a definite integral suitable for Leibniz differentiation.
pub(crate) fn is_leibniz_body(body: &Expr) -> bool {
    let Expr::Integral {
        body: integrand,
        var: Some(_),
        bounds: Some((lo, hi)),
    } = body
    else {
        return false;
    };
    !has_calculus_or_inf(integrand, 0) && !has_calculus_or_inf(lo, 0) && !has_calculus_or_inf(hi, 0)
}

/// Applies the Leibniz integral rule to `d^order/d(var)^order \int_{lo}^{hi} f(t) dt`.
pub(crate) fn differentiate_order(
    body: &Expr,
    var: &SymbolId,
    order: u8,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if order <= 1 {
        return differentiate(body, var);
    }
    let Some(first_outcome) = differentiate(body, var)? else {
        return Ok(None);
    };
    let Some(Answer::Expr(first)) = first_outcome.answer else {
        return Ok(None);
    };
    let rest = super::m3_deriv::build(&first, var, order - 1)?;
    let mut guards = first_outcome.guards;
    guards.extend(rest.guards);
    dedup_guards(&mut guards);
    let step0 = KernelStep {
        after: Expr::deriv(first, Some(var.clone()), order - 1),
        obligation: Obligation::DerivStep,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("deriv_chain"),
        detail: first_outcome.step.detail,
        substeps: Vec::new(),
    };
    let mut extra_steps = Vec::with_capacity(1 + rest.extra_steps.len());
    extra_steps.push((None, rest.step));
    extra_steps.extend(rest.extra_steps);
    Ok(Some(KernelOutcome {
        step: step0,
        answer: rest.answer,
        guards,
        extra_steps,
    }))
}

/// Applies the Leibniz integral rule to `d/d(var) \int_{lo}^{hi} f(t) dt`.
pub(crate) fn differentiate(
    body: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Integral {
        body: integrand,
        var: Some(dummy),
        bounds: Some((lo, hi)),
    } = body
    else {
        return Ok(None);
    };
    if !crate::verify::leibniz_supported(integrand, dummy, lo, hi, var) {
        return Err(Unsupported::OutOfScope("differentiation_not_supported"));
    }
    let (hi_prime, mut guards) = deriv_rules::differentiate(hi, var)?;
    let (lo_prime, lo_guards) = deriv_rules::differentiate(lo, var)?;
    guards.extend(lo_guards);
    let hi_prime_c = canon(&hi_prime)?;
    let lo_prime_c = canon(&lo_prime)?;
    let mut terms = Vec::new();
    let mut calc_lines = Vec::new();
    let mut budget = MAX_SUBST_NODES;
    if hi_prime_c != Expr::int(0) {
        let f_hi = subst_checked(integrand, dummy, hi, &mut budget)?;
        super::deriv::structural_guards(&f_hi, &mut guards);
        terms.push(Expr::mul(vec![f_hi, hi_prime]));
        calc_lines.push(bound_deriv_line(hi, var, &hi_prime_c));
    }
    if lo_prime_c != Expr::int(0) {
        let f_lo = subst_checked(integrand, dummy, lo, &mut budget)?;
        super::deriv::structural_guards(&f_lo, &mut guards);
        terms.push(Expr::mul(vec![Expr::int(-1), f_lo, lo_prime]));
        calc_lines.push(bound_deriv_line(lo, var, &lo_prime_c));
    }
    let raw = match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    };
    let simplified = canon(&raw)?;
    super::deriv::structural_guards(lo, &mut guards);
    super::deriv::structural_guards(hi, &mut guards);
    super::deriv::structural_guards(&simplified, &mut guards);
    dedup_guards(&mut guards);
    Ok(Some(build_outcome(raw, simplified, calc_lines, guards)))
}

fn build_outcome(
    raw: Expr,
    simplified: Expr,
    calc_lines: Vec<CalcLine>,
    guards: Vec<Constraint>,
) -> KernelOutcome {
    let detail = (!calc_lines.is_empty()).then_some(StepDetail::Calculations(calc_lines));
    let distinct = !crate::verify::is_no_op(&raw, &simplified)
        && crate::display_ast::expr_to_display(&raw)
            != crate::display_ast::expr_to_display(&simplified);
    if distinct {
        let step0 = KernelStep {
            after: raw,
            obligation: Obligation::DerivativeCheck,
            args: Vec::new(),
            kind: StepKind::Transform,
            rule: Some("deriv_chain"),
            detail,
            substeps: Vec::new(),
        };
        let step1 = KernelStep {
            after: simplified.clone(),
            obligation: Obligation::ExprIdentity,
            args: Vec::new(),
            kind: StepKind::Transform,
            rule: Some("deriv_eval_terms"),
            detail: None,
            substeps: Vec::new(),
        };
        return KernelOutcome {
            step: step0,
            answer: Some(Answer::Expr(simplified)),
            guards,
            extra_steps: vec![(None, step1)],
        };
    }
    let step0 = KernelStep {
        after: simplified.clone(),
        obligation: Obligation::DerivativeCheck,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some("deriv_chain"),
        detail,
        substeps: Vec::new(),
    };
    KernelOutcome {
        step: step0,
        answer: Some(Answer::Expr(simplified)),
        guards,
        extra_steps: Vec::new(),
    }
}

fn bound_deriv_line(bound: &Expr, var: &SymbolId, deriv: &Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(bound.clone(), Some(var.clone()), 1)),
        chain: vec![deriv.clone()],
        confidence: Confidence::Proved,
    }
}

fn dedup_guards(guards: &mut Vec<Constraint>) {
    let mut seen = std::collections::BTreeSet::new();
    guards.retain(|g| seen.insert(g.clone()));
}

fn spend_node(budget: &mut usize, cost: usize) -> Result<(), Unsupported> {
    *budget = budget
        .checked_sub(cost)
        .ok_or(Unsupported::OutOfScope("expr_node_budget_exceeded"))?;
    Ok(())
}

fn subst_checked(
    expr: &Expr,
    target: &SymbolId,
    replacement: &Expr,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    subst_var(
        expr,
        target,
        replacement,
        replacement.node_count(),
        replacement.depth(),
        0,
        budget,
    )
}

fn subst_list(
    items: &[Expr],
    target: &SymbolId,
    replacement: &Expr,
    rep: (usize, usize),
    depth: usize,
    budget: &mut usize,
) -> Result<Vec<Expr>, Unsupported> {
    items
        .iter()
        .map(|i| subst_var(i, target, replacement, rep.0, rep.1, depth, budget))
        .collect()
}

fn subst_var(
    expr: &Expr,
    target: &SymbolId,
    replacement: &Expr,
    rep_nodes: usize,
    rep_depth: usize,
    depth: usize,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    if depth > MAX_SUBST_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_budget_exceeded"));
    }
    let next = depth + 1;
    let rep = (rep_nodes, rep_depth);
    match expr {
        Expr::Symbol(s) if s == target => {
            if depth.saturating_add(rep_depth) > MAX_SUBST_DEPTH {
                return Err(Unsupported::OutOfScope("expr_depth_budget_exceeded"));
            }
            spend_node(budget, rep_nodes.max(1))?;
            Ok(replacement.clone())
        }
        Expr::Add(items) => {
            spend_node(budget, 1)?;
            Ok(Expr::add(subst_list(
                items,
                target,
                replacement,
                rep,
                next,
                budget,
            )?))
        }
        Expr::Mul(items) => {
            spend_node(budget, 1)?;
            Ok(Expr::mul(subst_list(
                items,
                target,
                replacement,
                rep,
                next,
                budget,
            )?))
        }
        Expr::Pow(b, e) => {
            spend_node(budget, 1)?;
            Ok(Expr::pow(
                subst_var(b, target, replacement, rep_nodes, rep_depth, next, budget)?,
                subst_var(e, target, replacement, rep_nodes, rep_depth, next, budget)?,
            ))
        }
        Expr::Func(k, args) => {
            spend_node(budget, 1)?;
            Ok(Expr::func(
                *k,
                subst_list(args, target, replacement, rep, next, budget)?,
            ))
        }
        other => {
            spend_node(budget, 1)?;
            Ok(other.clone())
        }
    }
}

fn has_calculus_or_inf(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_SUBST_DEPTH {
        return true;
    }
    matches!(
        expr,
        Expr::Const(MathConst::Infinity)
            | Expr::Deriv { .. }
            | Expr::Limit { .. }
            | Expr::Integral { .. }
            | Expr::EvalBar { .. }
            | Expr::Sum { .. }
            | Expr::Matrix(_)
            | Expr::Det(_)
            | Expr::FuncCall { .. }
            | Expr::Rel(_, _, _)
            | Expr::System(_)
    ) || expr.any_child(|c| has_calculus_or_inf(c, depth + 1))
}
