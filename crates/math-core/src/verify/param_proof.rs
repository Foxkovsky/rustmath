//! Parameter proof metadata common to full solutions, alternatives and subproofs.
mod standalone;

use super::obligations::VerificationContext;
use crate::ast::{Answer, Confidence, MethodId, Step, VerifyFailure};

use super::{domain_check::entails_domain, param_partition, param_verify};
use crate::ast::{
    BaseSet, BranchConnector, CaseSplitKind, Completeness, ConditionalBranch, Domain, Expr,
    Obligation, RelOp, StepDetail, StepKind, SymbolId,
};

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    confidence: Confidence,
    steps: &[Step],
) -> Option<VerifyFailure> {
    if let Err(failure) = super::answer_domain::check(ctx) {
        return Some(failure);
    }
    if !super::diophantine_v43_verify::valid_sum_frame(ctx, method, confidence, steps) {
        return Some(VerifyFailure::InvalidConclusion);
    }
    if steps.iter().any(super::lin_elim_ineq_verify::handles)
        || (method == MethodId::InequalitySystem
            && super::lin_elim_ineq_verify::is_lin_elim_system(ctx.original_problem))
    {
        return (!super::lin_elim_ineq_verify::valid_frame(ctx, method, confidence, steps))
            .then_some(VerifyFailure::InvalidConclusion);
    }
    if method == MethodId::InequalityParametric
        && steps.iter().any(|s| {
            matches!(
                s.rule.as_str(),
                "ineq_system_intersect" | "ineq_system_empty"
            )
        })
    {
        return Some(VerifyFailure::InvalidConclusion);
    }
    if let Some(Answer::Conditional { branches }) = ctx.answer {
        if steps.iter().any(|s| {
            s.obligation == Obligation::ParametricCaseSplit
                && s.after != *ctx.original_problem
                && s.after != s.before
                && !super::chain_equiv::chain_equiv(&s.after, ctx.original_problem)
        }) {
            return Some(VerifyFailure::InvalidConclusion);
        }
        if super::ineq_sys_verify::is_system(ctx.original_problem)
            || specialized_split(method, steps, branches)
        {
            return (confidence != Confidence::Proved
                || !valid_split(ctx, method, steps, branches))
            .then_some(VerifyFailure::InvalidConclusion);
        }
    } else if steps
        .iter()
        .any(|s| is_wave_split(s) || needs_system_split(s))
    {
        return Some(VerifyFailure::ParametricPartitionIncomplete);
    }
    if standalone::applies(ctx, method, steps) {
        return (confidence != Confidence::Proved || !standalone::valid(ctx, method, steps))
            .then_some(VerifyFailure::InvalidConclusion);
    }
    check_query(ctx, method, confidence, steps)
}

fn check_query(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    confidence: Confidence,
    steps: &[Step],
) -> Option<VerifyFailure> {
    let query = steps.iter().find(|step| {
        matches!(
            step.rule.as_str(),
            "param_v43_quad_solve"
                | "param_v43_trans_query"
                | "param_rad_abs_query"
                | "param_v43_sys_deriv_solve"
        )
    })?;
    let expected = if query.rule.as_str() == "param_rad_abs_query"
        && matches!(ctx.answer, Some(Answer::RootSet { .. }))
    {
        MethodId::ParametricStandard
    } else {
        MethodId::InequalityParametric
    };
    (steps.len() != 1 || method != expected || confidence != Confidence::Proved)
        .then_some(VerifyFailure::InvalidConclusion)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    Algebraic,
    Radical,
    Transcendental,
    System,
    LinearSystem,
    Rays,
    Extremum,
}

impl Split {
    fn select(problem: &Expr, rule: &str) -> Option<Self> {
        match (rule, problem) {
            ("ineq_rays_split", _) if super::ineq_sys_verify::is_system(problem) => {
                Some(Self::Rays)
            }
            ("system_parametric_split", Expr::System(rows))
                if !rows.is_empty()
                    && rows.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, ..))) =>
            {
                Some(Self::LinearSystem)
            }
            ("param_rad_abs_case_split", _) => Some(Self::Radical),
            ("param_v43_trans_split", Expr::Rel(..)) => Some(Self::Transcendental),
            ("param_v43_quad_split", Expr::Rel(..)) => Some(Self::Algebraic),
            ("param_v43_quad_split", Expr::System(rows))
                if rows.len() == 2
                    && rows.iter().all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _))) =>
            {
                Some(Self::System)
            }
            ("param_v43_quad_split", Expr::FuncCall { name, order: 0, .. })
                if matches!(name.as_str(), "opt_min" | "opt_max" | "tuple_expr") =>
            {
                Some(Self::Extremum)
            }
            _ => None,
        }
    }

    fn accepts_target(self, problem: &Expr, vars: &[SymbolId], method: MethodId) -> bool {
        let eq = match self {
            Self::Rays => {
                return method == MethodId::InequalityParametric
                    && matches!(vars,[x] if problem.free_symbols().contains(x));
            }
            Self::Extremum => return vars.is_empty() && method == MethodId::InequalityParametric,
            Self::LinearSystem => {
                let names = problem.free_symbols();
                return method == MethodId::SystemParametric
                    && (1..=4).contains(&vars.len())
                    && vars.windows(2).all(|a| a[0] < a[1])
                    && vars.iter().all(|x| names.contains(x));
            }
            Self::System => {
                return matches!(vars, [x, y] if x != y) && method == MethodId::SystemParametric;
            }
            _ if vars.len() != 1 => return false,
            Self::Algebraic if super::v43_param_ext_verify::is_trig_split(problem, &vars[0]) => {
                return method == MethodId::TrigEquation;
            }
            Self::Radical => {
                let Some(op) = super::param_v43_rad_abs_verify::split_operator(problem, &vars[0])
                else {
                    return false;
                };
                op == RelOp::Eq
            }
            _ => matches!(problem, Expr::Rel(RelOp::Eq, _, _)),
        };
        method
            == if eq {
                MethodId::ParametricStandard
            } else {
                MethodId::InequalityParametric
            }
    }

    fn leaf_rule(self) -> Option<&'static str> {
        Some(match self {
            Self::LinearSystem | Self::Rays => return None,
            Self::Radical => "param_rad_abs_branch",
            Self::Transcendental => "param_v43_trans_branch",
            Self::Extremum => "param_v43_sys_deriv_expr",
            Self::Algebraic | Self::System => "param_v43_quad_case",
        })
    }
}

fn specialized_split(method: MethodId, steps: &[Step], branches: &[ConditionalBranch]) -> bool {
    method == MethodId::SystemParametric
        || steps.iter().any(is_wave_split)
        || steps
            .iter()
            .chain(branches.iter().flat_map(|b| &b.steps))
            .any(|s| s.rule.as_str() == "system_parametric_split" || needs_system_split(s))
        || branches.iter().any(|b| b.steps.iter().any(is_wave_leaf))
}

fn needs_system_split(step: &Step) -> bool {
    super::system_minors::is_preparation(step)
        || matches!(
            step.rule.as_str(),
            "system_reciprocal_zero"
                | "system_reciprocal_line"
                | "system_reciprocal_result"
                | "system_free_line"
                | "system_free_pair"
        )
}

fn is_wave_split(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "param_v43_quad_split"
            | "param_rad_abs_case_split"
            | "param_v43_trans_split"
            | "ineq_rays_split"
    )
}

fn is_wave_leaf(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "param_rad_abs_branch"
            | "param_v43_trans_branch"
            | "param_v43_sys_deriv_expr"
            | "param_v43_quad_case"
    )
}

fn split_input<'a>(
    ctx: &VerificationContext<'a>,
    method: MethodId,
    kind: Split,
    prefix: &'a [Step],
) -> Option<&'a Expr> {
    let (input, rest) = match prefix {
        [mixed, rest @ ..]
            if method == MethodId::SystemParametric
                && mixed.rule.as_str() == "arith_mixed_to_improper"
                && mixed.obligation == Obligation::SystemEquivStep
                && mixed.kind == StepKind::Transform
                && mixed.confidence == Confidence::Proved
                && mixed.before == *ctx.original_problem
                && mixed.before != mixed.after
                && mixed.args.is_empty()
                && mixed.substeps.is_empty()
                && matches!(mixed.detail, Some(StepDetail::Calculations(_))) =>
        {
            (&mixed.after, rest)
        }
        _ => (ctx.original_problem, prefix),
    };
    if kind == Split::LinearSystem
        && ctx.target_vars.len() == 2
        && matches!(ctx.original_problem,Expr::System(rows) if rows.len()==2)
    {
        let [matrix] = rest else { return None };
        super::system_minors::connects(input, matrix).then_some(&matrix.after)
    } else {
        rest.is_empty().then_some(input)
    }
}

/// Validate both the proof header and the role of every branch before any
/// semantic checks. The classifier sees the original problem, including the
/// parameter that may disappear when a point guard is specialized.
fn valid_split(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    steps: &[Step],
    branches: &[ConditionalBranch],
) -> bool {
    let Some((step, prefix)) = steps.split_last() else {
        return false;
    };
    let Some(kind) = Split::select(ctx.original_problem, step.rule.as_str()) else {
        return false;
    };
    let Some(input) = split_input(ctx, method, kind, prefix) else {
        return false;
    };
    if !kind.accepts_target(ctx.original_problem, ctx.target_vars, method)
        || step.before != *input
        || step.before != step.after
        || step.kind != StepKind::Conclusion
        || step.confidence != Confidence::Proved
        || !step.args.is_empty()
        || !step.substeps.is_empty()
        || step.obligation != Obligation::ParametricCaseSplit
        || !matches!(
            step.detail,
            Some(StepDetail::CaseSplit {
                kind: CaseSplitKind::ParametricTree,
                connector: BranchConnector::Or,
                ..
            })
        )
    {
        return false;
    }
    let required = param_partition::problem_intrinsic_domain(ctx.original_problem, BaseSet::Real);
    if !same_domain(ctx.active_domain, &required) {
        return false;
    }
    let reciprocal = prefix
        .last()
        .is_some_and(|s| s.rule.as_str() == "system_reciprocal_minors");
    branches
        .iter()
        .all(|branch| valid_leaf(ctx, kind, branch, reciprocal))
}

fn same_domain(given: &Domain, required: &Domain) -> bool {
    given == required || entails_domain(given, required) && entails_domain(required, given)
}

fn valid_leaf(
    ctx: &VerificationContext<'_>,
    kind: Split,
    b: &ConditionalBranch,
    reciprocal: bool,
) -> bool {
    let [s] = b.steps.as_slice() else {
        return false;
    };
    let input = param_verify::substitute_params(ctx.original_problem, &b.condition);
    let mut domain = ctx.active_domain.clone();
    for guard in b.condition.guards() {
        domain.insert(guard.constraint());
    }
    if matches!(kind, Split::Algebraic | Split::System | Split::Extremum) {
        domain
            .constraints
            .extend(param_partition::problem_intrinsic_domain(&input, BaseSet::Real).constraints);
    }
    if let Some(c) = super::system_recip::projection(ctx.original_problem, ctx.target_vars, b) {
        domain.insert(c);
    }
    if !same_domain(&b.domain, &domain)
        || b.confidence != Confidence::Proved
        || s.confidence != Confidence::Proved
        || s.before != input
        || !s.args.is_empty()
        || !s.substeps.is_empty()
        || s.detail.is_some()
    {
        return false;
    }
    if kind == Split::LinearSystem {
        if s.kind != StepKind::Conclusion {
            return false;
        }
        let rule_matches = match &*b.answer {
            Answer::NoSolution { .. } => {
                super::system_recip::exclusion(ctx, &input, b, s.rule.as_str())
            }
            answer => s.rule.as_str() == answer.system_case_rule(reciprocal),
        };
        return rule_matches && linear_conclusion(&b.answer, s);
    }
    if kind == Split::Rays {
        // The inequality checker binds each displayed relation to these
        // endpoints and verifies both implications on the full guard.
        return s.kind == StepKind::Conclusion
            && conclusion_matches(kind, &b.answer, &s.obligation, ctx.target_vars, &b.domain);
    }
    if Some(s.rule.as_str()) != kind.leaf_rule() {
        return false;
    }
    if kind == Split::Extremum {
        return matches!(&*b.answer, Answer::Expr(v) if *v == s.after)
            && s.kind == StepKind::Transform
            && s.obligation == Obligation::ExprIdentity;
    }
    s.kind == StepKind::Conclusion
        && s.after == input
        && conclusion_matches(kind, &b.answer, &s.obligation, ctx.target_vars, &b.domain)
}

fn linear_conclusion(answer: &Answer, s: &Step) -> bool {
    match (answer, &s.obligation) {
        (
            Answer::SystemSolution {
                assignments,
                completeness: Completeness::Complete,
                ..
            },
            Obligation::SystemSubstitution,
        ) => {
            s.after
                == Expr::system(
                    assignments
                        .iter()
                        .map(|(x, f)| Expr::rel(RelOp::Eq, Expr::Symbol(x.clone()), f.clone()))
                        .collect(),
                )
        }
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ) => s.after == s.before,
        _ => false,
    }
}

fn conclusion_matches(
    kind: Split,
    answer: &Answer,
    ob: &Obligation,
    vars: &[SymbolId],
    domain: &Domain,
) -> bool {
    match (answer, ob) {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ) => true,
        (Answer::Identity(d), Obligation::IdentityProof) => d == domain,
        (Answer::IntervalSet { var, intervals }, Obligation::IntervalSignProof) => {
            vars == core::slice::from_ref(var) && !intervals.is_empty()
        }
        (Answer::PeriodicIntervalSet { var, intervals }, Obligation::TrigInequalityProof) => {
            vars == core::slice::from_ref(var) && !intervals.is_empty()
        }
        (
            Answer::PeriodicSet {
                var,
                families,
                completeness: Completeness::Complete,
            },
            Obligation::TrigEquationProof,
        ) => vars == core::slice::from_ref(var) && !families.is_empty(),
        (Answer::SystemSolution { .. }, Obligation::SystemSubstitution) => kind == Split::System,
        (
            Answer::SolutionTuples {
                completeness: Completeness::Complete,
                ..
            },
            Obligation::NonlinearSystemProof,
        ) => kind == Split::System,
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation { degree },
        ) if !roots.is_empty() && vars.len() == 1 => {
            let count = roots
                .iter()
                .map(|r| usize::from(r.multiplicity))
                .sum::<usize>();
            let expected = match kind {
                Split::Radical => 2,
                Split::Algebraic => count,
                _ => roots.len().min(4),
            };
            usize::from(*degree) == expected
                && roots.iter().all(|r| {
                    r.multiplicity == 1
                        || (kind == Split::Radical && r.multiplicity == 2)
                        || (kind == Split::Algebraic && r.multiplicity > 0)
                })
        }
        _ => false,
    }
}
