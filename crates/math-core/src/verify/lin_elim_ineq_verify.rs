//! Verify a projection by uniqueness and substitution, without solving for
//! either coordinate. Reconstruct the truth set separately from the subproof.
#![forbid(unsafe_code)]
use super::{
    domain_check, ineq_chart, ineq_verify::holds, interval_roots::certified_cuts,
    interval_scan::rel_parts, obligations::VerificationContext, system_verify,
};
use crate::ast::{
    Answer, Confidence, Domain, Expr, MethodId, Obligation, RelOp, Step, StepDetail, StepKind,
    SubProofRole, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly as P, unipoly::UniPoly};

pub(super) fn is_lin_elim_system(problem: &Expr) -> bool {
    let Expr::System(rows) = problem else {
        return false;
    };
    rows.len() >= 3
        && rows
            .iter()
            .filter(|row| matches!(row, Expr::Rel(RelOp::Eq, ..)))
            .count()
            == 2
        && rows.iter().all(|row| {
            matches!(
                row,
                Expr::Rel(
                    RelOp::Eq | RelOp::Gt | RelOp::Ge | RelOp::Lt | RelOp::Le,
                    ..
                )
            )
        })
}

pub(super) fn handles(step: &Step) -> bool {
    matches!(
        step.rule.as_str(),
        "system_project_coordinates"
            | "system_project_conditions"
            | "system_project_all"
            | "system_project_impossible"
    )
}

pub(super) fn valid_frame(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    confidence: Confidence,
    steps: &[Step],
) -> bool {
    let [first, last] = steps else { return false };
    method == MethodId::InequalitySystem
        && confidence == Confidence::Proved
        && first.rule.as_str() == "system_project_coordinates"
        && handles(last)
        && first.before == *ctx.original_problem
        && first.after == last.before
        && first.kind == StepKind::Transform
        && last.kind == StepKind::Conclusion
}

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    let valid = match ctx.target_vars {
        [param]
            if is_lin_elim_system(ctx.original_problem)
                && handles(step)
                && ctx.active_domain == &Domain::real()
                && ctx.target_var == Some(param)
                && step.confidence == Confidence::Proved
                && step.substeps.is_empty() =>
        {
            if step.rule.as_str() == "system_project_coordinates" {
                check_pair(ctx, step, param)
            } else {
                check_result(ctx, step, param)
            }
        }
        _ => None,
    };
    valid
        .is_none()
        .then_some(VerifyFailure::IntervalSignMismatch)
}

fn single_or_rows(expr: &Expr) -> &[Expr] {
    match expr {
        Expr::System(rows) => rows,
        _ => std::slice::from_ref(expr),
    }
}

fn polynomial(expr: &Expr) -> Option<P> {
    domain_check::check_domain(&Domain::real(), expr, &Expr::int(0)).ok()?;
    P::from_expr(expr).ok()?
}

fn check_pair(ctx: &VerificationContext<'_>, step: &Step, param: &SymbolId) -> Option<()> {
    if step.before != *ctx.original_problem
        || step.kind != StepKind::Transform
        || step.detail.is_some()
        || step.obligation != Obligation::Substitution
    {
        return None;
    }
    let mut vars = step.before.free_symbols();
    if !vars.remove(param) || vars.len() != 2 || step.args.len() != 2 {
        return None;
    }
    let vars: Vec<_> = vars.into_iter().collect();
    let mut pair = Vec::new();
    for (var, assignment) in vars.iter().zip(&step.args) {
        let (RelOp::Eq, Expr::Symbol(x), expr) = rel_parts(assignment)? else {
            return None;
        };
        if x != var || expr.free_symbols().iter().any(|s| s != param) {
            return None;
        }
        pair.push(polynomial(expr)?);
    }
    let mut matrix = Vec::new();
    let mut conditions = single_or_rows(&step.after).iter();
    for row in single_or_rows(&step.before) {
        let (op, left, right) = rel_parts(row)?;
        let mut p = polynomial(left)?.checked_sub(&polynomial(right)?).ok()?;
        if op == RelOp::Eq {
            matrix.push(system_verify::polynomial_row(&p, &vars)?.0);
        }
        // Neither polynomial contains a solved coordinate. Substituting
        // in either order is equivalent to simultaneous evaluation.
        for (x, value) in vars.iter().zip(&pair) {
            p = p.substitute_var(x, value).ok()?;
        }
        if op == RelOp::Eq {
            if !p.is_zero() {
                return None;
            }
        } else if *conditions.next()? != Expr::rel(op, p.to_expr(), Expr::int(0)) {
            return None;
        }
    }
    // A solution of a singular system does not establish an equivalence.
    let det = system_verify::determinant(&matrix)?;
    (conditions.next().is_none() && det.as_constant().is_some_and(|c| !c.is_zero())).then_some(())
}

fn check_conditions(
    ctx: &VerificationContext<'_>,
    step: &Step,
    active: Vec<&Expr>,
    impossible: bool,
) -> Option<()> {
    if impossible || active.is_empty() {
        let rule = if impossible {
            "system_project_impossible"
        } else {
            "system_project_all"
        };
        if step.rule.as_str() != rule || step.detail.is_some() {
            return None;
        }
    } else {
        let Some(StepDetail::SubProof(sub)) = &step.detail else {
            return None;
        };
        let method = match &sub.problem {
            Expr::System(items) => items.len() > 1 && sub.method == MethodId::InequalitySystem,
            Expr::Rel(..) => matches!(
                sub.method,
                MethodId::InequalityLinear | MethodId::InequalitySignChart
            ),
            _ => false,
        };
        if !method
            || step.rule.as_str() != "system_project_conditions"
            || sub.role != SubProofRole::SystemEliminated
            || sub.target_vars != ctx.target_vars
            || sub.domain != Domain::real()
            || sub.confidence != Confidence::Proved
            || !single_or_rows(&sub.problem).iter().eq(active)
            || Some(&sub.answer) != ctx.answer
        {
            return None;
        }
    }
    Some(())
}

fn check_result(ctx: &VerificationContext<'_>, step: &Step, param: &SymbolId) -> Option<()> {
    if step.kind != StepKind::Conclusion
        || step.before != step.after
        || !matches!(step.args.as_slice(),[Expr::Symbol(x)] if x==param)
        || !matches!(
            (ctx.answer?, &step.obligation),
            (Answer::IntervalSet { .. }, Obligation::IntervalSignProof)
                | (Answer::NoSolution { .. }, Obligation::NoSolutionProof)
        )
    {
        return None;
    }
    let mut cuts = Vec::new();
    let mut tests = Vec::new();
    let mut active = Vec::new();
    let mut impossible = false;
    for row in single_or_rows(&step.before) {
        let (op, l, r) = rel_parts(row)?;
        if *r != Expr::int(0) || matches!(op, RelOp::Eq | RelOp::Neq) {
            return None;
        }
        let p = polynomial(l)?;
        if let Some(value) = p.constant_value() {
            impossible |= !holds(op, value.cmp(&Rat::zero()));
        } else {
            let poly = UniPoly::from_sparse(&p, param).ok()?;
            cuts.extend(certified_cuts(&poly)?);
            tests.push((op, poly));
            active.push(row);
        }
    }
    check_conditions(ctx, step, active, impossible)?;
    ineq_chart::valid_set(ctx, param, cuts, |x| {
        if impossible {
            return Some(false);
        }
        for (op, p) in &tests {
            if !holds(*op, domain_check::surd_sign(&p.eval_surd(x).ok()?)?) {
                return Some(false);
            }
        }
        Some(true)
    })
}
