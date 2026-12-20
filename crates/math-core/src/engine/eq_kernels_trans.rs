//! Transcendental, logarithmic and absolute kernel adapters for equation solving.

use crate::ast::{
    Answer, BaseSet, Constraint, Expr, InjectiveKind, Obligation, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep, no_solution, outcome};
use super::log_eq::{self, LogStep};
use super::poly_extract::rat_expr;
use super::transcendental_eq::{self, ExpStep, TransSolution};

pub(crate) use super::trans_steps::quadratic_exp_solution;

pub(super) fn exp_injective(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let step = match transcendental_eq::exp_apply(current, var)? {
        None => transcendental_eq::exp_apply(problem, var)?,
        found => found,
    };
    if step.is_some() {
        return Ok(step.and_then(|step| injective_step(current, step)));
    }
    match scaled_injective(current, var)? {
        Some(outcome) => Ok(Some(outcome)),
        None => Ok(None),
    }
}

fn injective_step(current: &Expr, step: ExpStep) -> Option<KernelOutcome> {
    match step {
        ExpStep::NoSolution => Some(no_solution(current)),
        ExpStep::SameBase(after) => Some(injective_outcome(after, InjectiveKind::ExpSameBase)),
        ExpStep::TakeLog(after) => Some(injective_outcome(after, InjectiveKind::ExpTakeLog)),
    }
}

fn scaled_injective(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((coefficient, base, exponent, value)) = transcendental_eq::scaled_isolated(current)
    else {
        return Ok(None);
    };
    let target = if coefficient.is_one() {
        value
    } else {
        canon(&Expr::mul(vec![
            value,
            Expr::pow(rat_expr(&coefficient), Expr::int(-1)),
        ]))?
    };
    let normalized = Expr::rel(RelOp::Eq, Expr::pow(base, exponent), target);
    let Some(step) = transcendental_eq::exp_apply(&normalized, var)? else {
        return Ok(None);
    };
    Ok(injective_step(current, step))
}

pub(super) fn log_injective(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let step =
        log_eq::log_apply_step(current, var).or_else(|| log_eq::log_apply_step(problem, var));
    Ok(step.map(|step| match step {
        LogStep::Lift(after) => injective_outcome(after, InjectiveKind::LogLift),
        LogStep::SameBase(after) => injective_outcome(after, InjectiveKind::LogSameBase),
    }))
}

fn injective_outcome(after: Expr, kind: InjectiveKind) -> KernelOutcome {
    outcome(after, Obligation::ApplyInjective { kind }, None, Vec::new())
}

pub(super) fn final_from(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    guards: &[Constraint],
    solver: fn(&Expr, &SymbolId) -> Result<TransSolution, Unsupported>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let solution = solver(problem, var)?;
    let mut result = match solution {
        TransSolution::NoSolution => trans_no_solution(current),
        TransSolution::Identity(domain) => {
            let mut result = outcome(
                current.clone(),
                Obligation::IdentityProof,
                Some(Answer::Identity(domain.clone())),
                Vec::new(),
            );
            result.guards = domain.constraints.into_iter().collect();
            result
        }
        TransSolution::Interval { var, intervals } => {
            let mut result = outcome(
                current.clone(),
                Obligation::IntervalSignProof,
                Some(Answer::IntervalSet { var, intervals }),
                Vec::new(),
            );
            result.guards = guards.to_vec();
            result
        }
        TransSolution::Roots { kept, discarded } if kept.is_empty() => {
            super::eq_kernels::with_root_checks(
                trans_no_solution(current),
                problem,
                var,
                guards,
                &[],
                &discarded,
            )
        }
        TransSolution::Roots { kept, discarded } => {
            let base = outcome(
                current.clone(),
                Obligation::DomainFilter {
                    discarded: discarded.clone(),
                },
                Some(Answer::RootSet {
                    roots: kept.clone(),
                    completeness: super::eq_kernels::filter_completeness(current, var),
                }),
                discarded.clone(),
            );
            super::eq_kernels::with_root_checks(base, problem, var, guards, &kept, &discarded)
        }
    };
    if result.step.detail.is_none()
        && let Some(items) = super::abs_eq::split_items(problem, var)
    {
        result.step.detail = Some(super::abs_eq::split_detail(items));
    }
    if let Some(prefix) = intermediate_step(current, problem, var)? {
        let terminal = core::mem::replace(&mut result.step, prefix);
        result.extra_steps.push((None, terminal));
    }
    Ok(Some(result))
}

/// Calculation step shown before the terminal root filtering.
fn intermediate_step(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelStep>, Unsupported> {
    if let Some(step) = super::param_steps::abs_sum_step(current, problem, var)? {
        return Ok(Some(step));
    }
    Ok(super::param_steps::exp_quad_step(current, problem, var))
}

fn trans_no_solution(current: &Expr) -> KernelOutcome {
    outcome(
        current.clone(),
        Obligation::NoSolutionProof,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        Vec::new(),
    )
}

pub(super) fn flatten_terms(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Add(items) => items.iter().flat_map(flatten_terms).collect(),
        other => vec![other.clone()],
    }
}

pub(super) fn has_var_power(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(_, exponent) => {
            exponent.free_symbols().contains(var)
                || exponent.any_child(|child| has_var_power(child, var))
        }
        other => other.any_child(|child| has_var_power(child, var)),
    }
}

pub(super) fn isolate_scaled(
    current: &Expr,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((_coefficient, after)) = transcendental_eq::isolate_scaled(problem) else {
        return Ok(None);
    };
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(after, Obligation::EqAddSub, None, Vec::new())))
}

pub(super) fn isolate_single_abs(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let residual = crate::canon::canon(&super::alg_eq::difference(left, right))?;
    let mut found: Option<(Rat, Expr)> = None;
    let mut rest = Vec::new();
    for term in flatten_terms(&residual) {
        if let Some((coeff, inner)) = super::abs_eq::scaled_abs(&term) {
            if found.is_some() {
                return Ok(None);
            }
            found = Some((coeff, inner.clone()));
        } else if super::classify_helpers::contains_abs(&term, var) {
            return Ok(None);
        } else {
            rest.push(term);
        }
    }
    let Some((coeff, inner)) = found else {
        return Ok(None);
    };
    let neg_inv = Rat::from_i64(-1)
        .checked_div(&coeff)
        .map_err(super::poly_extract::num_error)?;
    let sum = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let rhs = crate::canon::canon(&Expr::mul(vec![
        super::poly_extract::rat_expr(&neg_inv),
        sum,
    ]))?;
    Ok(Some((inner, rhs)))
}
