//! Independently prove coverage on lines or polynomial curves. A witness
//! must attain the bound in the original coordinates. On a vertical
//! interval every value is bounded by an endpoint or a stationary value.
use super::{
    exact_eval::{Values, constant_expr_value, eval_with},
    fiber_extrema::bound,
    interval_roots::compare_surds,
    obligations::VerificationContext,
};
use crate::{
    ast::{Answer, BaseSet, Expr, Obligation, RelOp, Step, StepKind, SymbolId},
    canon::surd::QuadSurd as Q,
    num::Rat,
    poly::{MultiPoly as M, UniPoly as U, planar::Problem},
};
use core::cmp::Ordering;

fn attained(problem: &Problem, point: &Values, claimed: &Q) -> Option<()> {
    let at = |p: &M| eval_with(&p.to_expr(), point);
    for (op, q) in &problem.conditions {
        if !op.accepts(at(q)?.sign_real().ok()?) {
            return None;
        }
    }
    let mut value = at(&problem.objective)?;
    if problem.absolute && value.sign_real().ok()? == Ordering::Less {
        value = Q::from_rat(&Rat::zero()).checked_sub(&value).ok()?;
    }
    compare_surds(&value, claimed)?.is_eq().then_some(())
}

/// Rebuild the section by sparse substitution. The inequalities include
/// the other sides, so an inactive side contributes only feasible points.
fn section(task: &Problem, axis: usize, s: &M, claim: &Q) -> Option<()> {
    let free = &task.vars[axis];
    let other = &task.vars[1 - axis];
    let restrict = |p: &M| U::from_sparse(&p.substitute_var(other, s).ok()?, free).ok();
    let mut guards = Vec::new();
    for (op, p) in &task.conditions {
        guards.push((*op, restrict(p)?));
    }
    let p = restrict(&task.objective)?;
    if task.absolute {
        let neg = p.checked_neg().ok()?;
        guards.push((RelOp::Ge, p.clone()));
        bound(&p, &guards, task.minimum, claim)?;
        guards.pop();
        guards.push((RelOp::Le, p));
        bound(&neg, &guards, task.minimum, claim)?;
    } else {
        bound(&p, &guards, task.minimum, claim)?;
    }
    Some(())
}

fn line(p: &M, s: &SymbolId) -> Option<(M, bool)> {
    if p.degree_in(s) != 1 {
        return None;
    }
    let c = p.coeffs_in(s);
    let pivot = c.get(&1)?.as_constant()?;
    let intercept = c.get(&0).cloned().unwrap_or_else(M::zero);
    let y = intercept
        .checked_scale(&pivot.checked_recip().ok()?.neg_val())
        .ok()?;
    // A nonzero constant pivot proves uniqueness on every fiber.
    p.substitute_var(s, &y)
        .ok()?
        .is_zero()
        .then_some((y, pivot.is_positive()))
}

/// Verify all endpoints, then rule out an adverse ray. If the quadratic
/// bends towards the requested extremum, its vertex is mandatory too.
fn strip(task: &Problem, axis: usize, claim: &Q) -> Option<()> {
    let s = &task.vars[1 - axis];
    if task.absolute || task.objective.degree_in(s) > 2 {
        return None;
    }
    let (mut lower, mut upper) = (false, false);
    for (op, p) in &task.conditions {
        if p.degree_in(s) == 0 {
            continue;
        }
        let (y, positive) = line(p, s)?;
        match if positive { *op } else { op.converse() } {
            RelOp::Eq => {
                lower = true;
                upper = true;
            }
            RelOp::Le => upper = true,
            RelOp::Ge => lower = true,
            _ => return None,
        }
        section(task, axis, &y, claim)?;
    }
    let c = task.objective.coeffs_in(s);
    let b = c.get(&1).cloned().unwrap_or_else(M::zero);
    if let Some(q) = c.get(&2) {
        let a = q.as_constant()?;
        if a.is_positive() == task.minimum {
            let d = a.checked_add(a).ok()?.checked_recip().ok()?.neg_val();
            return section(task, axis, &b.checked_scale(&d).ok()?, claim);
        }
        return (lower && upper).then_some(());
    }
    if lower && upper {
        return Some(());
    }
    if b.is_zero() {
        return if lower || upper {
            Some(())
        } else {
            section(task, axis, &M::zero(), claim)
        };
    }
    if b.as_constant()?.is_positive() == task.minimum {
        lower.then_some(())
    } else {
        upper.then_some(())
    }
}

/// Remove a selected equality only after testing the original witness.
/// Each graph must divide that row. A remaining univariate factor may
/// be discarded only when Sturm counts no real zeros on the whole line.
fn graphs(mut task: Problem, proof: &[Expr], claim: &Q) -> Option<()> {
    let [Expr::Int(i), branches @ ..] = proof else {
        return None;
    };
    let row = usize::try_from(i.to_i64()?).ok()?;
    if branches.is_empty() || task.conditions.get(row)?.0 != RelOp::Eq {
        return None;
    }
    let mut residual = task.conditions.remove(row).1;
    if residual.is_zero() {
        return None;
    }
    for branch in branches {
        let Expr::Rel(RelOp::Eq, left, right) = branch else {
            return None;
        };
        let Expr::Symbol(name) = left.as_ref() else {
            return None;
        };
        let axis = 1 - task.vars.iter().position(|v| v == name)?;
        if right.free_symbols().iter().any(|v| v != &task.vars[axis]) {
            return None;
        }
        let h = M::from_expr(right).ok()??;
        let factor = M::var(name.clone()).checked_sub(&h).ok()?;
        residual = residual.exact_div_by(&factor).ok()??;
        while let Some(q) = residual.exact_div_by(&factor).ok()? {
            residual = q;
        }
        section(&task, axis, &h, claim)?;
    }
    crate::poly::sturm::poly_has_no_real_roots(&residual).then_some(())
}

pub(super) fn applies(step: &Step) -> bool {
    step.rule.as_str() == "opt_extremum_cert" && step.kind == StepKind::Conclusion
}

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let Some(Answer::Expr(answer)) = ctx.answer else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real
        || step.before != *ctx.original_problem
        || step.after != *answer
        || step.obligation != Obligation::FunctionAnalysisCheck
    {
        return None;
    }
    let task = Problem::read(ctx.original_problem)?;
    let claim = constant_expr_value(answer)?;
    let [x, y, proof @ ..] = step.args.as_slice() else {
        return None;
    };
    let point = Values::from([
        (task.vars[0].clone(), constant_expr_value(x)?),
        (task.vars[1].clone(), constant_expr_value(y)?),
    ]);
    attained(&task, &point, &claim)?;
    if proof.is_empty() {
        (0..2).find_map(|axis| strip(&task, axis, &claim))
    } else {
        graphs(task, proof, &claim)
    }
}
