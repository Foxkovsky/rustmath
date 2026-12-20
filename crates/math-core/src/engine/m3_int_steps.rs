//! Textbook multi-step reasoning for M3 indefinite integrals.
//!
//! Each builder emits the exact verified intermediates for linearity, `u`-sub,
//! by-parts/cyclic identities and partial fractions.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Constraint, Expr, FuncKind, MethodId, Obligation, Step, StepDetail, SymbolId,
    Unsupported,
};

use crate::canon::canon;

use super::integrate;
use super::integrate_parts;
use super::integrate_trig;
use super::kernels::{KernelOutcome, KernelStep};

/// Shape of a genuine by-parts solve.
#[derive(Clone, Debug)]
pub(crate) enum PartsKind {
    Standard(Box<integrate_parts::Plan>),
    Cyclic {
        expansion: Expr,
    },
    Rewrite {
        /// Equivalent integrand after the identity.
        rewritten: Expr,
    },
}

/// Exact by-parts/cyclic/trig-rewrite trace.
#[derive(Clone, Debug)]
pub(crate) struct PartsTrace {
    /// Shape and its intermediates.
    pub(crate) kind: PartsKind,
}

/// Builds the full multi-step outcome for one indefinite-integral method.
pub(crate) fn outcome(
    method: MethodId,
    body: &Expr,
    var: &SymbolId,
    antiderivative: Expr,
) -> Result<KernelOutcome, Unsupported> {
    let steps = match method {
        MethodId::IntegralTable => {
            super::steps_m3_integral::table_steps(body, var, &antiderivative)?
        }
        MethodId::IntegralSubstitution => {
            super::steps_m3_integral::substitution_steps(body, var, &antiderivative)?
        }
        MethodId::IntegralByParts => {
            super::m3_int_steps_detail::parts_steps(body, var, &antiderivative)?
        }
        MethodId::IntegralPartialFractions => {
            super::m3_int_steps_detail::fraction_steps(body, var, &antiderivative)?
        }
        _ => Vec::new(),
    };
    Ok(finish(method, body, var, steps, antiderivative))
}

fn finish(
    method: MethodId,
    body: &Expr,
    var: &SymbolId,
    mut steps: Vec<KernelStep>,
    antiderivative: Expr,
) -> KernelOutcome {
    let answer = integrate::antiderivative_answer(antiderivative, var.clone());
    if steps.is_empty() {
        steps.push(KernelStep {
            after: answer_expr(&answer).unwrap_or_else(|| body.clone()),
            obligation: Obligation::AntiderivativeCheck,
            args: super::steps_m3_integral::method_shapes(method, body, var),
            kind: Step::default_kind_for(&Obligation::AntiderivativeCheck),
            rule: Some(rule_for(method)),
            detail: derivative_detail(method, body, var, &answer),
            substeps: Vec::new(),
        });
    }
    let mut guards = structural_guards(method, body, &answer, var);
    let body_syms = body.free_symbols();
    for item in &steps {
        let mut step_guards = Vec::new();
        super::deriv::structural_guards(&item.after, &mut step_guards);
        guards.extend(step_guards.into_iter().filter(|g| match g {
            Constraint::NonZero(e)
            | Constraint::NonNegative(e)
            | Constraint::Positive(e)
            | Constraint::Negative(e)
            | Constraint::Zero(e) => e.free_symbols().is_subset(&body_syms),
        }));
    }
    let step = steps.remove(0);
    KernelOutcome {
        step,
        answer: Some(answer),
        guards,
        extra_steps: steps.into_iter().map(|item| (None, item)).collect(),
    }
}

/// Non-zero guards required by the integrand, its factored substitution form, and the derivative.
fn structural_guards(
    method: MethodId,
    body: &Expr,
    answer: &Answer,
    var: &SymbolId,
) -> Vec<Constraint> {
    let mut guards = Vec::new();
    super::deriv::structural_guards(body, &mut guards);
    super::m2_domain::collect_pow_guards(body, &mut guards);
    if method == MethodId::IntegralSubstitution {
        collect_trig_pole_guards(body, &mut guards);
        if let Ok(prepared) = super::integrate_usub::prepare_body(body, var)
            && prepared != *body
        {
            super::deriv::structural_guards(&prepared, &mut guards);
            collect_trig_pole_guards(&prepared, &mut guards);
        }
        if let Ok(Some(trace)) = integrate::substitution_trace(body, var, 0) {
            let back = integrate::replace(&trace.reduced, &Expr::Symbol(trace.var), &trace.inner);
            super::deriv::structural_guards(&back, &mut guards);
            collect_trig_pole_guards(&back, &mut guards);
        } else if let Ok(Some(trace)) =
            super::integrate_weierstrass::rationalizing_step_trace(body, var)
        {
            super::deriv::structural_guards(&trace.differential, &mut guards);
            let back = integrate::replace(&trace.reduced, &Expr::Symbol(trace.var), &trace.inner);
            super::deriv::structural_guards(&back, &mut guards);
        }
    }
    let Answer::Antiderivative { expr, .. } = answer else {
        return guards;
    };
    super::m2_domain::collect_pow_guards(expr, &mut guards);
    let Ok((derivative, deriv_guards)) = super::deriv_rules::differentiate(expr, var) else {
        return guards;
    };
    guards.extend(deriv_guards);
    super::deriv::structural_guards(&derivative, &mut guards);
    guards
}

/// Adds pole guards (`cos(u) != 0`, `sin(u) != 0`, `sinh(u) != 0`) needed by `u`-sub rewriting.
fn collect_trig_pole_guards(expr: &Expr, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Func(kind, args) => {
            if let Some(u) = args.first()
                && !u.free_symbols().is_empty()
            {
                let pole = match kind {
                    FuncKind::Tan | FuncKind::Sec => Some(FuncKind::Cos),
                    FuncKind::Cot | FuncKind::Csc => Some(FuncKind::Sin),
                    FuncKind::Coth | FuncKind::Csch => Some(FuncKind::Sinh),
                    _ => None,
                };
                if let Some(func) = pole {
                    guards.push(Constraint::non_zero(Expr::func(func, vec![u.clone()])));
                }
            }
            for arg in args {
                collect_trig_pole_guards(arg, guards);
            }
        }
        Expr::Pow(base, exp) => {
            collect_trig_pole_guards(base, guards);
            collect_trig_pole_guards(exp, guards);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_trig_pole_guards(item, guards);
            }
        }
        _ => {}
    }
}

fn answer_expr(answer: &Answer) -> Option<Expr> {
    match answer {
        Answer::Antiderivative { expr, .. } => Some(expr.clone()),
        _ => None,
    }
}

fn rule_for(method: MethodId) -> &'static str {
    match method {
        MethodId::IntegralSubstitution => "integrate_substitution",
        MethodId::IntegralByParts => "integrate_by_parts",
        MethodId::IntegralPartialFractions => "integrate_partial_fractions",
        _ => "integrate_table",
    }
}

/// Termwise sum for by-parts only when at least one term is a genuine parts term.
pub(crate) fn parts_sum(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    let expanded_storage;
    let target = if let Some(expanded) = super::integrate_expand::expand_for_integration(expr, var)?
    {
        expanded_storage = expanded;
        &expanded_storage
    } else if matches!(expr, Expr::Add(_)) {
        expr
    } else {
        return Ok(None);
    };
    let Expr::Add(items) = target else {
        return Ok(None);
    };
    let mut genuine = false;
    for item in items {
        if integrate_parts::integrate(item, var, depth + 1)?.is_some() {
            genuine = true;
            break;
        }
    }
    if !genuine {
        return Ok(None);
    }
    let mut terms = Vec::with_capacity(items.len());
    for item in items {
        let Some(term) = integrate::basic(item, var, depth + 1)? else {
            return Ok(None);
        };
        terms.push(term);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

pub(crate) fn step(
    after: Expr,
    obligation: Obligation,
    rule: &'static str,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        kind: Step::default_kind_for(&obligation),
        obligation,
        args,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(crate) fn final_step(after: Expr, rule: &'static str, args: Vec<Expr>) -> KernelStep {
    step(after, Obligation::AntiderivativeCheck, rule, args, None)
}

/// Exact trace for a genuinely by-parts-solvable integrand.
pub(crate) fn parts_trace(body: &Expr, var: &SymbolId) -> Result<Option<PartsTrace>, Unsupported> {
    let merged = integrate_parts::merge_powers(body)?;
    if integrate_parts::has_constant_factor(&merged, var) {
        return Ok(None);
    }
    if integrate_trig::self_cyclic(&merged, var)?.is_some() {
        let Some(expansion) = parts_expansion(&merged, var)? else {
            return Ok(None);
        };
        return Ok(Some(PartsTrace {
            kind: PartsKind::Cyclic { expansion },
        }));
    }
    if integrate_trig::integrate(&merged, var)?.is_some() {
        let Some(rewritten) = integrate_trig::trig_rewrite(&merged, var)? else {
            return Ok(None);
        };
        return Ok(Some(PartsTrace {
            kind: PartsKind::Rewrite { rewritten },
        }));
    }
    if integrate_parts::cyclic(&merged, var)?.is_some() {
        let expansion = match super::integrate_cyclic::cyclic_expansion(&merged, var)? {
            Some(exp) => Some(exp),
            None => parts_expansion(&merged, var)?,
        };
        let Some(expansion) = expansion else {
            return Ok(None);
        };
        return Ok(Some(PartsTrace {
            kind: PartsKind::Cyclic { expansion },
        }));
    }
    let Some(plan) = integrate_parts::plan_parts(&merged, var, 0)? else {
        return Ok(None);
    };
    Ok(Some(PartsTrace {
        kind: PartsKind::Standard(Box::new(plan)),
    }))
}

fn parts_expansion(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    Ok(integrate_parts::plan_parts(expr, var, 0)?.map(|plan| plan.expansion))
}

/// Structural occurrence test used to keep assignment details honest.
pub(crate) fn occurs(expr: &Expr, needle: &Expr) -> bool {
    expr == needle || expr.any_child(|child| occurs(child, needle))
}

// For a direct substitution or partial fraction primitive, show the reverse chain rule.
fn derivative_detail(
    method: MethodId,
    body: &Expr,
    var: &SymbolId,
    answer: &Answer,
) -> Option<StepDetail> {
    if !matches!(
        method,
        MethodId::IntegralSubstitution | MethodId::IntegralPartialFractions
    ) {
        return None;
    }
    let Answer::Antiderivative { expr, .. } = answer else {
        return None;
    };
    if expr.node_count() > 96 || body.node_count() > 96 {
        return None;
    }
    let formula = Expr::deriv(expr.clone(), Some(var.clone()), 1);
    super::deriv_rules::derivative_verified(&formula, var, body).then(|| {
        StepDetail::Calculations(vec![crate::ast::CalcLine {
            kind: crate::ast::CalcKind::Deriv,
            lhs: None,
            var: Some(var.clone()),
            formula: Some(formula),
            chain: vec![body.clone()],
            confidence: crate::ast::Confidence::Proved,
        }])
    })
}

/// Builds the verified partial-fraction coefficient sub-proof with numerator identity.
pub(super) fn fraction_proof(
    problem: Expr,
    answer: Answer,
    identity: Option<(Expr, Expr)>,
) -> crate::ast::SubProof {
    use crate::ast::{Confidence, Domain, RuleId, SubProof, SubProofRole};

    let target_vars = match &answer {
        Answer::SystemSolution { assignments, .. } => assignments.keys().cloned().collect(),
        _ => Vec::new(),
    };
    let identity_line = build_identity_line(identity);
    if let Some(proof) = solve_fraction_system(&problem, &answer, &target_vars, &identity_line) {
        return proof;
    }
    let mut step = Step::conclusion(
        RuleId::new("integrate_partial_decomp"),
        problem.clone(),
        problem.clone(),
        Obligation::SystemSubstitution,
        Confidence::Proved,
        Vec::new(),
    );
    if let Some(line) = identity_line {
        step.detail = Some(StepDetail::Calculations(vec![line]));
    }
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

fn build_identity_line(identity: Option<(Expr, Expr)>) -> Option<crate::ast::CalcLine> {
    let (rem, rhs) = identity?;
    let mut chain = vec![rhs.clone()];
    if let Ok(expanded) = crate::canon::canon_expand(&rhs)
        && expanded != rhs
        && crate::verify::calc_chain_equiv(&rhs, &expanded)
    {
        chain.push(expanded);
    }
    Some(crate::ast::CalcLine {
        kind: crate::ast::CalcKind::ExprChain,
        lhs: Some(rem),
        var: None,
        formula: None,
        chain,
        confidence: crate::ast::Confidence::Proved,
    })
}

fn solve_fraction_system(
    problem: &Expr,
    answer: &Answer,
    target_vars: &[SymbolId],
    identity_line: &Option<crate::ast::CalcLine>,
) -> Option<crate::ast::SubProof> {
    use crate::ast::{Confidence, Opts, RuleId, SubProof, SubProofRole};

    if target_vars.is_empty() {
        return None;
    }
    let opts_elim = Opts::new()
        .with_system_vars(target_vars.to_vec())
        .with_method(MethodId::SystemElimination);
    let opts_any = Opts::new().with_system_vars(target_vars.to_vec());
    let mut solved = crate::solve(problem, &opts_elim)
        .or_else(|_| crate::solve(problem, &opts_any))
        .ok()?;
    if solved.confidence != Confidence::Proved || !same_system_assignments(&solved.answer, answer) {
        return None;
    }
    if let Some(line) = identity_line.clone() {
        let intro = Step::conclusion(
            RuleId::new("integrate_partial_decomp"),
            solved.problem.clone(),
            solved.problem.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            Vec::new(),
        )
        .with_detail(StepDetail::Calculations(vec![line]));
        solved.steps.insert(0, intro);
    }
    Some(SubProof {
        role: SubProofRole::PartialFracSystem,
        problem: solved.problem,
        method: solved.method,
        target_vars: solved.target_vars,
        domain: solved.domain,
        steps: solved.steps,
        answer: solved.answer,
        confidence: solved.confidence,
    })
}

fn same_system_assignments(left: &Answer, right: &Answer) -> bool {
    match (left, right) {
        (
            Answer::SystemSolution {
                assignments: a,
                free_vars: fa,
                ..
            },
            Answer::SystemSolution {
                assignments: b,
                free_vars: fb,
                ..
            },
        ) => {
            fa.is_empty()
                && fb.is_empty()
                && a.len() == b.len()
                && a.iter().all(|(k, v)| {
                    b.get(k)
                        .is_some_and(|bv| crate::verify::calc_chain_equiv(v, bv))
                })
        }
        _ => false,
    }
}
