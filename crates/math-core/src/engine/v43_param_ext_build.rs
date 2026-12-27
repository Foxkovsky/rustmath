//! Solution, interval, and conditional-branch builders for `v43_param_ext`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Condition, Confidence, Expr, Interval, MAX_CONDITIONAL_BRANCHES, MethodId, Obligation,
    Report, RuleId, Solution, Step, SymbolId,
};
use crate::num::Rat;
use crate::verify::verify;

pub(super) use super::super::param_cells::{assemble_intervals, linear_guard};
use super::v43_param_ext_dom::{build_branch, intrinsic_domain, obligation_for_answer};

/// Raw conditional branch before assembly and verification.
pub(super) struct RawBranch {
    pub(super) condition: Condition,
    pub(super) answer: Answer,
    pub(super) rule: &'static str,
}

/// Builds a coalesced 1D linear-guard branch partition over sorted rational cuts.
pub(super) fn build_merged_1d_rat_branches<F>(
    param: &SymbolId,
    crit: &[Rat],
    rule: &'static str,
    mut ans_at: F,
) -> Option<Vec<RawBranch>>
where
    F: FnMut(&Rat) -> Option<Answer>,
{
    let cuts = crit
        .iter()
        .map(crate::canon::surd::QuadSurd::from_rat)
        .collect::<Vec<_>>();
    let runs = super::super::param_cells::classify(param, &cuts, |r, _| ans_at(r.a()))?;
    Some(
        runs.into_iter()
            .map(|(condition, answer)| RawBranch {
                condition,
                answer,
                rule,
            })
            .collect(),
    )
}

pub(super) fn finalize_param_set(
    input: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
) -> Option<(Solution, Report)> {
    super::super::param_cells::finish(input, param, intervals, "param_v43_sys_deriv_solve")
}

pub(super) fn finalize_expr_ans(input: &Expr, claimed: Expr) -> Option<(Solution, Report)> {
    let mut dom = intrinsic_domain(input);
    for c in intrinsic_domain(&claimed).constraints {
        dom.insert(c);
    }
    let step = Step::transform(
        RuleId::new("param_v43_sys_deriv_expr"),
        input.clone(),
        claimed.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(claimed),
        alternatives: Vec::new(),
        domain: dom,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

pub(super) fn finalize_uniform(
    problem: &Expr,
    target_vars: Vec<SymbolId>,
    answer: Answer,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let domain = intrinsic_domain(problem);
    let step = Step::conclusion(
        RuleId::new("param_v43_trans_uniform"),
        problem.clone(),
        problem.clone(),
        obligation_for_answer(&answer),
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars,
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

pub(super) fn finalize_conditional(
    problem: &Expr,
    target_vars: Vec<SymbolId>,
    method: MethodId,
    mut raw_branches: Vec<RawBranch>,
) -> Option<(Solution, Report)> {
    if raw_branches.is_empty() || raw_branches.len() > MAX_CONDITIONAL_BRANCHES {
        return None;
    }
    raw_branches.sort_by(|a, b| a.condition.cmp(&b.condition));
    let intrinsic = intrinsic_domain(problem);
    let mut branches = Vec::with_capacity(raw_branches.len());
    for raw in raw_branches {
        branches.push(build_branch(problem, &intrinsic, raw)?);
    }
    let top_step = Step::conclusion(
        RuleId::new("param_v43_quad_split"),
        problem.clone(),
        problem.clone(),
        Obligation::ParametricCaseSplit,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(super::super::parametric_helpers::split_detail(&branches));
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars,
        steps: vec![top_step],
        answer: Answer::Conditional { branches },
        alternatives: Vec::new(),
        domain: intrinsic,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}
