//! One-step parameter theorems have no branch guards. The original problem
//! alone determines their domain, even if a forged answer contains poles.
use super::super::{obligations::VerificationContext, param_partition, param_v43_trans_verify};
use super::{Split, conclusion_matches, same_domain};
use crate::ast::{Answer, BaseSet, Confidence, Expr, MethodId, Obligation, RelOp, Step, StepKind};

pub(super) fn applies(ctx: &VerificationContext<'_>, method: MethodId, steps: &[Step]) -> bool {
    if steps.iter().any(|s| {
        super::is_wave_leaf(s)
            || super::super::planar_extrema::applies(s)
            || matches!(
                s.rule.as_str(),
                "param_v43_trans_uniform" | "param_rad_abs_odd_root" | "system_parametric_split"
            )
    }) {
        return true;
    }
    // A changed rule name must not let a single-step parameter theorem
    // masquerade as an ordinary substitution or trig conclusion.
    match (method, ctx.answer, steps) {
        (MethodId::InequalityParametric, Some(Answer::Expr(_)), _) => true,
        (MethodId::SystemParametric, Some(Answer::SystemSolution { .. }), [s]) => {
            s.before == s.after
        }
        (_, Some(Answer::PeriodicSet { .. } | Answer::PeriodicIntervalSet { .. }), [s])
            if s.before == s.after =>
        {
            ctx.target_var
                .is_some_and(|x| param_v43_trans_verify::is_trig_uniform(ctx.original_problem, x))
        }
        _ => false,
    }
}

pub(super) fn valid(ctx: &VerificationContext<'_>, method: MethodId, steps: &[Step]) -> bool {
    let ([s], Some(answer)) = (steps, ctx.answer) else {
        return false;
    };
    let problem = ctx.original_problem;
    let required = param_partition::problem_intrinsic_domain(problem, BaseSet::Real);
    if s.confidence != Confidence::Proved
        || s.before != *problem
        || !s.substeps.is_empty()
        || s.detail.is_some()
        || !same_domain(ctx.active_domain, &required)
    {
        return false;
    }
    if super::super::planar_extrema::applies(s) {
        return method == MethodId::FunctionAnalyze
            && ctx.target_vars.is_empty()
            && s.obligation == Obligation::FunctionAnalysisCheck
            && matches!(s.args.as_slice(), [_, _] | [_, _, Expr::Int(_), _, ..]);
    }
    if s.rule.as_str() == "param_v43_sys_deriv_expr" {
        return expr_role(ctx, s, answer, method);
    }
    if s.kind != StepKind::Conclusion || !s.args.is_empty() {
        return false;
    }
    if s.rule.as_str() == "system_parametric_split" {
        return Split::select(problem, s.rule.as_str()) == Some(Split::LinearSystem)
            && Split::LinearSystem.accepts_target(problem, ctx.target_vars, method)
            && super::linear_conclusion(answer, s);
    }
    if s.rule.as_str() == "param_rad_abs_odd_root" {
        return ctx.target_vars.len() == 1
            && method == MethodId::ParametricStandard
            && s.obligation == Obligation::RootIsolation { degree: 1 };
    }
    if s.after != *problem {
        return false;
    }
    let family = match (s.rule.as_str(), problem) {
        ("param_rad_abs_branch", _) => Split::Radical,
        ("param_v43_trans_uniform", Expr::System(_)) => Split::System,
        ("param_v43_trans_uniform", Expr::Rel(..)) => Split::Transcendental,
        _ => return false,
    };
    let vars = ctx.target_vars;
    let target_ok = match (family, vars) {
        (Split::Transcendental, [var]) if param_v43_trans_verify::is_trig_uniform(problem, var) => {
            let eq = matches!(problem, Expr::Rel(RelOp::Eq, _, _));
            method
                == if eq {
                    MethodId::TrigEquation
                } else {
                    MethodId::TrigInequality
                }
        }
        _ => family.accepts_target(problem, vars, method),
    };
    target_ok && conclusion_matches(family, answer, &s.obligation, vars, ctx.active_domain)
}

/// The same rule also finishes a function optimization with witnesses or
/// a set evaluation without witnesses. Only parameter proofs are transforms.
fn expr_role(ctx: &VerificationContext<'_>, s: &Step, answer: &Answer, method: MethodId) -> bool {
    if !ctx.target_vars.is_empty()
        || s.obligation != Obligation::ExprIdentity
        || !matches!(answer, Answer::Expr(e) if *e == s.after)
    {
        return false;
    }
    match s.kind {
        StepKind::Transform => method == MethodId::InequalityParametric && s.args.is_empty(),
        StepKind::Conclusion if contains_opt(ctx.original_problem) => {
            method == MethodId::FunctionAnalyze
        }
        StepKind::Conclusion => method == MethodId::ArithmeticStandard && s.args.is_empty(),
    }
}

fn contains_opt(expr: &Expr) -> bool {
    matches!(expr, Expr::FuncCall {name, order:0, ..} if matches!(name.as_str(),
        "opt_min" | "opt_max" | "opt_argmin" | "opt_argmax"))
        || expr.any_child(contains_opt)
}
