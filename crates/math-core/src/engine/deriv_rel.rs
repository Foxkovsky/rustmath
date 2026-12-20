//! Solver wrapper for equations and inequalities containing embedded derivatives
//! (e.g., `d/dx(f(x)) + g(x) = 0` or `d/dx(f(x)) <= d/dx(g(x))`).
//!
//! Evaluates each embedded `Expr::Deriv` via the verified calculus solver,
//! substitutes the exact derivatives into the relation, delegates the resulting
//! scalar relation to the verified solver pipeline, and re-verifies the combined
//! proof end-to-end.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Confidence, Expr, Obligation, Opts, Report, RuleId, Solution, Step, StepKind,
    Unsupported,
};
use crate::verify::verify;

const MAX_DEPTH: usize = 48;
const MAX_DERIVS: usize = 8;

/// True when `input` is a single-variable relation containing at least one explicit
/// `Expr::Deriv` (never an ODE with a dependent variable) and no other calculus/matrix nodes.
pub(crate) fn is_deriv_relation(input: &Expr) -> bool {
    let Expr::Rel(_, left, right) = input else {
        return false;
    };
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    let mut count = 0usize;
    scan_expr(left, &var, &mut count, 0)
        && scan_expr(right, &var, &mut count, 0)
        && count > 0
        && count <= MAX_DERIVS
}

fn scan_expr(expr: &Expr, target: &crate::ast::SymbolId, count: &mut usize, depth: usize) -> bool {
    if depth > MAX_DEPTH || *count > MAX_DERIVS {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Deriv { body, var, .. } => {
            if var.as_ref() != Some(target)
                || matches!(body.as_ref(), Expr::Symbol(_))
                || !body.free_symbols().contains(target)
            {
                return false;
            }
            *count += 1;
            scan_no_forbidden(body, next)
        }
        Expr::FuncCall { .. }
        | Expr::Integral { .. }
        | Expr::Limit { .. }
        | Expr::Sum { .. }
        | Expr::EvalBar { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::System(_)
        | Expr::Rel(..) => false,
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().all(|x| scan_expr(x, target, count, next))
        }
        Expr::Pow(b, e) => scan_expr(b, target, count, next) && scan_expr(e, target, count, next),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => true,
    }
}

fn scan_no_forbidden(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Deriv { .. }
        | Expr::FuncCall { .. }
        | Expr::Integral { .. }
        | Expr::Limit { .. }
        | Expr::Sum { .. }
        | Expr::EvalBar { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::System(_)
        | Expr::Rel(..) => false,
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().all(|x| scan_no_forbidden(x, next))
        }
        Expr::Pow(b, e) => scan_no_forbidden(b, next) && scan_no_forbidden(e, next),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => true,
    }
}

fn expand_derivs(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_budget_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Deriv { .. } => {
            let sol = super::api::solve(expr, &Opts::new())?;
            if sol.confidence != Confidence::Proved {
                return Err(Unsupported::OutOfScope("calculus_pending_m3"));
            }
            let Answer::Expr(val) = sol.answer else {
                return Err(Unsupported::OutOfScope("calculus_pending_m3"));
            };
            Ok(val)
        }
        Expr::Add(xs) => Ok(Expr::add(
            xs.iter()
                .map(|x| expand_derivs(x, next))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Mul(xs) => Ok(Expr::mul(
            xs.iter()
                .map(|x| expand_derivs(x, next))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Expr::Pow(b, e) => Ok(Expr::pow(expand_derivs(b, next)?, expand_derivs(e, next)?)),
        Expr::Func(kind, xs) => Ok(Expr::func(
            *kind,
            xs.iter()
                .map(|x| expand_derivs(x, next))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        other => Ok(other.clone()),
    }
}

/// Solves a relation with embedded derivatives by evaluating all derivatives in Step 1
/// and delegating the resulting relation to the verified solver pipeline.
pub(crate) fn solve_deriv_relation(
    input: &Expr,
    opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let Expr::Rel(op, left, right) = input else {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    };
    let exp_left = expand_derivs(left, 0)?;
    let exp_right = expand_derivs(right, 0)?;
    let expanded = Expr::rel(*op, exp_left, exp_right);
    if expanded == *input || crate::verify::is_no_op(input, &expanded) {
        return Err(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    let (mut inner, _) = super::api::solve_inner(&expanded, opts)?;
    let expand_step = Step {
        rule: RuleId::new("deriv_eval_terms"),
        before: input.clone(),
        after: expanded,
        obligation: Obligation::DerivativeCheck,
        confidence: Confidence::Proved,
        args: Vec::new(),
        kind: StepKind::Transform,
        detail: None,
        substeps: Vec::new(),
    };
    inner.steps.insert(0, expand_step);
    inner.alternatives.clear();
    inner.alternative_eligible_count = 0;
    inner.problem = input.clone();
    let report = verify(&inner);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("verification_failed"));
    }
    Ok((inner, report))
}
