//! Projection onto an explicitly requested parameter. Eliminate a unique
//! polynomial pair, retaining every inequality (including constant rows).
#![forbid(unsafe_code)]
use super::{ineq_extra::holds, real_domain::intrinsic_domain, systems_param::rank};
use crate::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, Interval, MethodId, Obligation, Opts, RelOp, Report,
    RuleId, Solution, Step, StepDetail, SymbolId, Unsupported, substitution::substitute,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::verify;
use std::collections::BTreeMap;

pub(crate) fn is_lin_elim_ineq(input: &Expr, opts: &Opts) -> bool {
    let (Expr::System(rows), Some(param)) = (input, opts.target_var()) else {
        return false;
    };
    if rows.len() < 3
        || opts.allow_complex()
        || opts.system_vars().is_some()
        || opts
            .method()
            .is_some_and(|m| m != MethodId::InequalitySystem)
    {
        return false;
    }
    let syms = input.free_symbols();
    syms.len() == 3
        && syms.contains(param)
        && rows
            .iter()
            .filter(|r| matches!(r, Expr::Rel(RelOp::Eq, ..)))
            .count()
            == 2
        && rows.iter().all(|r| {
            matches!(
                r,
                Expr::Rel(
                    RelOp::Eq | RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge,
                    ..
                )
            )
        })
}

fn conditions(mut rows: Vec<Expr>) -> Expr {
    if rows.len() == 1 {
        rows.remove(0)
    } else {
        Expr::system(rows)
    }
}

fn residual(l: &Expr, r: &Expr) -> Option<MultiPoly> {
    MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()
}

fn project(input: &Expr, param: &SymbolId) -> Option<(Step, Vec<Expr>, bool)> {
    let Expr::System(rows) = input else {
        return None;
    };
    if intrinsic_domain(input) != Domain::real() {
        return None;
    }
    let vars: Vec<_> = input
        .free_symbols()
        .into_iter()
        .filter(|s| s != param)
        .collect();
    let mut eqs = Vec::new();
    let mut restrictions = Vec::new();
    for row in rows {
        let Expr::Rel(op, l, r) = row else {
            return None;
        };
        // Check the original expressions before inserting any zero coordinate.
        residual(l, r)?;
        if *op == RelOp::Eq {
            eqs.push(row.clone());
        } else {
            restrictions.push(row);
        }
    }
    let pair = rank::polynomial_pair(&Expr::system(eqs), &vars)?;
    let mapping: BTreeMap<_, _> = vars.into_iter().zip(pair).collect();
    let args = mapping
        .iter()
        .map(|(x, v)| Expr::rel(RelOp::Eq, Expr::Symbol(x.clone()), v.clone()))
        .collect();
    let mut all = Vec::new();
    let mut variable = Vec::new();
    let mut impossible = false;
    for row in restrictions {
        let Expr::Rel(op, l, r) = substitute(row, &mapping) else {
            return None;
        };
        let p = residual(&l, &r)?;
        let reduced = Expr::rel(op, p.to_expr(), Expr::int(0));
        if let Some(value) = p.constant_value() {
            impossible |= !holds(op, value.cmp(&Rat::zero()));
        } else {
            variable.push(reduced.clone());
        }
        all.push(reduced);
    }
    let rewrite = Step::transform(
        RuleId::new("system_project_coordinates"),
        input.clone(),
        conditions(all),
        Obligation::Substitution,
        Confidence::Proved,
        args,
    );
    Some((rewrite, variable, impossible))
}

fn solve_conditions(
    param: &SymbolId,
    active: Vec<Expr>,
    impossible: bool,
) -> Result<(&'static str, Answer, Option<StepDetail>), Unsupported> {
    Ok(if impossible {
        (
            "system_project_impossible",
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            None,
        )
    } else if active.is_empty() {
        (
            "system_project_all",
            Answer::IntervalSet {
                var: param.clone(),
                intervals: vec![Interval::all_reals()],
            },
            None,
        )
    } else {
        let sub = super::api::solve(
            &conditions(active),
            &Opts::new().with_target_var(param.clone()),
        )?;
        if sub.confidence != Confidence::Proved {
            return Err(Unsupported::OutOfScope("lin_elim_subproof_unproved"));
        }
        (
            "system_project_conditions",
            sub.answer.clone(),
            Some(StepDetail::SubProof(Box::new(
                crate::ast::SubProof::eliminated(sub),
            ))),
        )
    })
}

pub(crate) fn solve(input: &Expr, opts: &Opts) -> Result<(Solution, Report), Unsupported> {
    let param = opts
        .target_var()
        .ok_or(Unsupported::OutOfScope("missing_target_var"))?;
    let (rewrite, active, impossible) =
        project(input, param).ok_or(Unsupported::OutOfScope("singular_or_nonlinear_2x2"))?;
    let (rule, answer, detail) = solve_conditions(param, active, impossible)?;
    let obligation = match &answer {
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        _ => return Err(Unsupported::OutOfScope("lin_elim_answer_kind")),
    };
    let mut last = Step::conclusion(
        RuleId::new(rule),
        rewrite.after.clone(),
        rewrite.after.clone(),
        obligation,
        Confidence::Proved,
        vec![Expr::Symbol(param.clone())],
    );
    last.detail = detail;
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalitySystem,
        target_vars: vec![param.clone()],
        steps: vec![rewrite, last],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("lin_elim_verification_failed"));
    }
    Ok((solution, report))
}
