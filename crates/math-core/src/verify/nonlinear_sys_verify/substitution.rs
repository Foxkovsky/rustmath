//! A constant nonzero pivot gives exactly one pair per admissible real root.
use super::{VerificationContext, check_tuple_lines, equations, isolate, residual, substitute_one};
use crate::ast::{
    Answer, BaseSet, CalcKind, Completeness, Constraint, Expr, RelOp, Step, StepDetail,
    SubProofRole, SymbolId,
};
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check, rational_eval, sturm};

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let rows = equations(ctx.original_problem).ok()?;
    let rule = step.rule.as_str();
    if rule == "system_nonlinear_solve_reduced"
        && let Some(StepDetail::SubProof(proof)) = &step.detail
        && (proof.problem != step.after
            || proof.role != SubProofRole::ReducedEquation
            || !matches!(step.args.as_slice(), [Expr::Symbol(x)] if proof.target_vars == [x.clone()]))
    {
        return None;
    }
    let free = step.after.free_symbols();
    let pivots = ctx
        .target_vars
        .iter()
        .filter(|v| !free.contains(*v))
        .cloned()
        .collect::<Vec<_>>();
    let binding = rows
        .iter()
        .enumerate()
        .filter_map(|(i, row)| isolate(&residual(row), &pivots).map(|(p, v)| (i, p, v)))
        .min_by_key(|(i, _, _)| !super::linear(&residual(&rows[*i]), ctx.target_vars));
    let Some((i, pivot, value)) = binding else {
        if let Some(pair) = super::symmetric::Circle::parse(rows, ctx.target_vars) {
            return pair.check(ctx, step);
        }
        return (!matches!(rule, "sys_nonlinear_subst" | "sys_nonlinear_symmetric")
            && rows
                .iter()
                .all(|row| isolate(&residual(row), ctx.target_vars).is_none()))
        .then_some(());
    };
    let var = ctx.target_vars.iter().find(|x| **x != pivot)?;
    let replaced = substitute_one(&rows[1 - i], &pivot, &value);
    if matches!(step.before, Expr::System(_)) {
        if !matches!(
            rule,
            "sys_nonlinear_subst" | "sys_nonlinear_no_solution" | "sys_nonlinear_symmetric"
        ) {
            return None;
        }
        check_lines(step, &pivot, &value, &replaced)?;
        domain_check::check_domain(ctx.active_domain, &replaced, &step.after).ok()?;
        check_count(ctx, count_roots(&replaced, &step.after, var)?)?;
    }
    if rule == "system_nonlinear_back_sub" {
        let Some(Answer::SolutionTuples { tuples, .. }) = ctx.answer else {
            return None;
        };
        if !matches!(step.detail, Some(StepDetail::Calculations(_))) {
            return None;
        }
        check_tuple_lines(step, tuples, Some((&pivot, &value)))?;
    }
    Some(())
}

pub(super) fn check_count(ctx: &VerificationContext<'_>, count: usize) -> Option<()> {
    match ctx.answer {
        None => Some(()),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) if count == 0 => Some(()),
        Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        }) if vars == ctx.target_vars && tuples.len() == count => Some(()),
        _ => None,
    }
}

fn check_lines(step: &Step, pivot: &SymbolId, value: &Expr, replaced: &Expr) -> Option<()> {
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return None;
    };
    let [isolated, target] = lines.as_slice() else {
        return None;
    };
    (lines
        .iter()
        .all(|l| l.kind == CalcKind::ExprChain && l.formula.is_none() && l.var.is_none())
        && isolated.lhs == Some(Expr::Symbol(pivot.clone()))
        && isolated.chain == std::slice::from_ref(value)
        && target.lhs.is_none()
        && target.chain == std::slice::from_ref(replaced))
    .then_some(())
}

fn count_roots(replaced: &Expr, reduced: &Expr, var: &SymbolId) -> Option<usize> {
    let Expr::Rel(RelOp::Eq, l, r) = replaced else {
        return None;
    };
    let Expr::Rel(RelOp::Eq, p, zero) = reduced else {
        return None;
    };
    let (n, d) = rational_eval::univariate_fraction(l, r, var)?;
    let gcd = n.checked_gcd(&d).ok()?;
    let numer = n.checked_div_rem(&gcd).ok()?.0;
    if **zero != Expr::int(0) || numer.is_zero() {
        return None;
    }
    if **p != residual(replaced) {
        let shown = UniPoly::from_expr(p, var).ok()??;
        if shown.is_zero() || numer.monic().ok()? != shown.monic().ok()? {
            return None;
        }
    }
    // Cancelled denominators still exclude points from the original equation.
    let mut allowed = sturm::square_free_part(&numer).ok()?;
    let mut guards = std::collections::BTreeSet::new();
    domain_check::collect_required(replaced, BaseSet::Real, &mut guards);
    for guard in guards {
        let Constraint::NonZero(expr) = guard else {
            return None;
        };
        let (factor, _) = rational_eval::univariate_fraction(&expr, &Expr::int(0), var)?;
        let excluded = allowed.checked_gcd(&factor).ok()?;
        allowed = allowed.checked_div_rem(&excluded).ok()?.0;
    }
    sturm::real_root_count(&allowed).ok()
}
