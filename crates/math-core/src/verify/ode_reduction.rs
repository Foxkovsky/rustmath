//! Differential reductions and initial values, independently of the chosen integration method.
use super::super::domain_check::substitute_expr;
use super::super::obligations::VerificationContext;
use super::super::{diff, eval, m4_support, ode_step_support, ode_verify, trig_equiv};
use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Domain, Expr, FuncKind, OdeSolution, RelOp, Step,
    SymbolId, VerifyFailure,
};
use ode_step_support::{add, expand_formal_derivs, mul, residual, split_equations};

fn valid(e: &Expr, y: &SymbolId, x: &SymbolId) -> bool {
    match e {
        Expr::Deriv { body, var, order } => {
            *order == 1 && **body == Expr::Symbol(y.clone()) && var.as_ref().is_none_or(|v| v == x)
        }
        Expr::FuncCall { .. } => false,
        _ => !e.any_child(|child| !valid(child, y, x)),
    }
}

// Certify A y' + B = 0 by polynomial identity in a fresh slope marker.
fn coefficients(e: &Expr, y: &SymbolId, x: &SymbolId) -> Option<(Expr, Expr)> {
    let marker = SymbolId::new("#slope");
    if x == y || !valid(e, y, x) || e.free_symbols().contains(&marker) {
        return None;
    }
    let at = |slope: Expr| ode_verify::substitute_ode(e, y, &[Expr::Symbol(y.clone()), slope]);
    let b = at(Expr::int(0))?;
    let symbolic = at(Expr::Symbol(marker.clone()))?;
    let a = diff::differentiate(&symbolic, &marker).ok()?;
    let linear = add(vec![
        mul(vec![a.clone(), Expr::Symbol(marker.clone())]),
        b.clone(),
    ]);
    if a.free_symbols().contains(&marker) || !m4_support::same(&linear, &symbolic) {
        return None;
    }
    Some((a, b))
}

pub(super) fn reduction(
    ctx: &VerificationContext<'_>,
    step: &Step,
    y: &SymbolId,
    x: &SymbolId,
) -> Option<bool> {
    let (before, conditions) = split_equations(&step.before)?;
    if !ode_step_support::contains_deriv(&before) || !ode_step_support::contains_deriv(&step.after)
    {
        return None;
    }
    let (after, rest) = split_equations(&step.after)?;
    if ctx.active_domain.base_set != BaseSet::Real
        || conditions != rest
        || step.before != *ctx.original_problem
        || after.node_count() > 512
    {
        return None;
    }
    super::super::domain_check::check_domain(ctx.active_domain, &before, &after).ok()?;
    if conditions.is_empty() && ode_verify::quotient::separated(ctx, &after, y, x) {
        return Some(true);
    }
    let (a, b) = coefficients(&residual(&before)?, y, x)?;
    let expanded = expand_formal_derivs(&residual(&after)?, y, x)?;
    let (c, d) = coefficients(&expanded, y, x)?;
    if m4_support::is_zero(&a) || m4_support::is_zero(&c) {
        return None;
    }
    // A cross product alone loses the equation on the zero set of the leading coefficient.
    if !nonzero(ctx.active_domain, &a)
        || !(nonzero(ctx.active_domain, &c)
            || super::super::ode_completeness::nonzero_multiplier(&c, Some(ctx.active_domain)))
    {
        return None;
    }
    Some(m4_support::same(&mul(vec![a, d]), &mul(vec![b, c])))
}

fn nonzero(domain: &Domain, e: &Expr) -> bool {
    m4_support::sign_of(e).is_some_and(|s| !s.is_eq())
        || super::super::domain_check::covers(domain, &Constraint::NonZero(e.clone()))
        || domain
            .constraints
            .iter()
            .any(|guard| matches!(guard, Constraint::NonZero(value) if m4_support::same(e, value)))
}

pub(in super::super) fn condition_parts<'a>(
    condition: &'a Expr,
    y: &SymbolId,
) -> Option<(u8, &'a Expr, &'a Expr)> {
    let Expr::Rel(RelOp::Eq, a, b) = condition else {
        return None;
    };
    for (call, claimed) in [(a, b), (b, a)] {
        if let Expr::FuncCall { name, order, args } = call.as_ref()
            && name == y
            && let [point] = args.as_slice()
            && point.free_symbols().is_empty()
            && claimed.free_symbols().is_empty()
        {
            return Some((*order, point, claimed));
        }
    }
    None
}

fn initial<'a>(conditions: &'a [Expr], y: &SymbolId) -> Option<(&'a Expr, &'a Expr)> {
    let [condition] = conditions else {
        return None;
    };
    let (0, t, v) = condition_parts(condition, y)? else {
        return None;
    };
    ((eval::constant_value(t).is_some()
        || crate::verify::rat_interval::is_finite_real_const(t, 0)
            && crate::verify::trig_equiv_angles::pi_multiple(t).is_some())
        && eval::constant_value(v).is_some())
    .then_some((t, v))
}

/// An initial-value calculation must specialize this very family at the
/// supplied point. A different equation with its own proof proves nothing
/// about the integration constant in the parent step.
pub(crate) fn bound_initial(
    ctx: &VerificationContext<'_>,
    step: &Step,
    sol: &OdeSolution,
    conditions: &[Expr],
) -> Option<()> {
    use crate::ast::{StepDetail, SubProofRole};
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        // A direct replay validates the whole IVP. Specializing a
        // preceding general family also needs its own derivation.
        return (&step.before == ctx.original_problem).then_some(());
    };
    if proof.role != SubProofRole::OdeIvp
        || proof.domain.base_set != BaseSet::Real
        || proof.confidence != Confidence::Proved
        || proof.steps.is_empty()
    {
        return None;
    }
    if let Answer::Ode(child) = &proof.answer {
        return (child == sol
            && &proof.problem == ctx.original_problem
            && super::super::domain_check::entails_domain(ctx.active_domain, &proof.domain)
            && proof.target_vars.as_slice() == std::slice::from_ref(&sol.dependent_var))
        .then_some(());
    }
    scalar_specialization(ctx, step, sol, conditions, proof)
}

fn scalar_specialization(
    ctx: &VerificationContext<'_>,
    step: &Step,
    sol: &OdeSolution,
    conditions: &[Expr],
    proof: &crate::ast::SubProof,
) -> Option<()> {
    let Answer::RootSet {
        roots,
        completeness: crate::ast::Completeness::Complete,
    } = &proof.answer
    else {
        return None;
    };
    let [root] = roots.as_slice() else {
        return None;
    };
    let [k] = proof.target_vars.as_slice() else {
        return None;
    };
    let [condition] = conditions else {
        return None;
    };
    let (y, x) = (&sol.dependent_var, &sol.independent_var);
    let (0, t, v) = condition_parts(condition, y)? else {
        return None;
    };
    let (family, kept) = split_equations(&step.before)?;
    let Expr::Rel(RelOp::Eq, left, right) = &family else {
        return None;
    };
    if kept != conditions
        || !ode_step_support::is_constant_symbol(k)
        || k == x
        || k == y
        || ctx.original_problem.free_symbols().contains(k)
        || !family.free_symbols().contains(y)
        || !family.free_symbols().contains(k)
        || !root.expr.free_symbols().is_empty()
    {
        return None;
    }
    let at = |side: &Expr| substitute(side, y, x, t, v);
    let eq = Expr::rel(RelOp::Eq, at(left), at(right));
    if eq != proof.problem
        || !super::super::domain_check::intrinsic_only(&proof.domain, &eq)
        || super::super::domain_check::check_domain(&proof.domain, &eq, &root.expr).is_err()
    {
        return None;
    }
    let result = ode_verify::relation_value(&sol.relation, y, x).ok()?;
    let actual = |side: &Expr| substitute_expr(&substitute_expr(side, k, &root.expr), y, &result);
    ode_step_support::equivalent(&actual(left), &actual(right), y).then_some(())
}

fn substitute(e: &Expr, y: &SymbolId, x: &SymbolId, t: &Expr, v: &Expr) -> Expr {
    substitute_expr(&substitute_expr(e, x, t), y, v)
}

fn contradiction(original: &Expr, y: &SymbolId, x: &SymbolId, claimed: &Expr) -> Option<bool> {
    let (eq, conditions) = split_equations(original)?;
    let (t, v) = initial(&conditions, y)?;
    if !ode_step_support::contains_deriv(&eq) || !valid(&eq, y, x) {
        return None;
    }
    let (a, b) = coefficients(&residual(&eq)?, y, x)?;
    let a = eval::constant_value(&substitute(&a, y, x, t, v))?;
    let b = eval::constant_value(&substitute(&b, y, x, t, v))?;
    let actual = eval::constant_value(&residual(claimed)?)?;
    Some(a.is_zero() && !b.is_zero() && b == actual)
}

pub(super) fn point(
    ctx: &VerificationContext<'_>,
    step: &Step,
    y: &SymbolId,
    x: &SymbolId,
) -> Option<bool> {
    let (eq, conditions) = split_equations(&step.after)?;
    let (_, original) = split_equations(ctx.original_problem)?;
    if conditions != original
        || ctx.active_domain.base_set != BaseSet::Real
        || step.before != *ctx.original_problem
    {
        return None;
    }
    contradiction(ctx.original_problem, y, x, &eq)
}

pub(crate) fn no_solution(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(rows) = ctx.original_problem else {
        return None;
    };
    let (eq, conditions) = split_equations(ctx.original_problem)?;
    let [Expr::Rel(RelOp::Eq, a, b)] = conditions.as_slice() else {
        return None;
    };
    let y = [a, b].into_iter().find_map(|e| {
        if let Expr::FuncCall { name, .. } = e.as_ref() {
            Some(name)
        } else {
            None
        }
    })?;
    let mut names = eq.free_symbols();
    names.remove(y);
    let x = names.pop_first()?;
    let (claim, rest) = split_equations(&step.before)?;
    let ok = ctx.active_domain.base_set == BaseSet::Real
        && matches!(
            ctx.answer,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real
            })
        )
        && rows.len() == 2
        && rest == conditions
        && claim == step.after
        && contradiction(ctx.original_problem, y, &x, &claim) == Some(true);
    Some(
        ok.then_some(Confidence::Proved)
            .ok_or(VerifyFailure::NoSolutionUnproved),
    )
}

// Even a genuine first integral can be undefined at a specified initial point.
pub(crate) fn initial_in_domain(
    domain: &Domain,
    solution: &OdeSolution,
    conditions: &[Expr],
) -> Option<bool> {
    let (y, x) = (&solution.dependent_var, &solution.independent_var);
    let (t, v) = initial(conditions, y)?;
    let sign = |e: &Expr| {
        let value = fold_logs(&substitute(e, y, x, t, v));
        if let Expr::Func(kind, args) = &value
            && let [angle] = args.as_slice()
            && let Some(exact) = crate::verify::trig_equiv_angles::special_value(*kind, angle)
        {
            return m4_support::sign_of(&exact);
        }
        m4_support::sign_of(&value)
    };
    for constraint in &domain.constraints {
        let holds = match constraint {
            Constraint::NonZero(e) => !sign(e)?.is_eq(),
            Constraint::NonNegative(e) => !sign(e)?.is_lt(),
            Constraint::Positive(e) => sign(e)?.is_gt(),
            Constraint::Negative(e) => sign(e)?.is_lt(),
            Constraint::Zero(e) => sign(e)?.is_eq(),
        };
        if !holds {
            return Some(false);
        }
    }
    Some(true)
}

pub(crate) fn implicit_ivp(
    equation: &Expr,
    solution: &OdeSolution,
    conditions: &[Expr],
) -> Option<bool> {
    let (y, x) = (&solution.dependent_var, &solution.independent_var);
    let (t, v) = initial(conditions, y)?;
    let rel = residual(&solution.relation)?;
    if !solution.constants.is_empty()
        || !solution.singular_solutions.is_empty()
        || rel.free_symbols().iter().any(|s| s != x && s != y)
    {
        return None;
    }
    let at = |e: &Expr| substitute(e, y, x, t, v);
    let (a, _) = coefficients(&residual(equation)?, y, x)?;
    let dy = diff::differentiate(&rel, y).ok()?;
    for value in [at(&dy), at(&a)] {
        if m4_support::sign_of(&fold_logs(&value))?.is_eq() {
            return None;
        }
    }
    let initial = fold_logs(&at(&rel));
    Some(trig_equiv::equivalent(&initial, &Expr::int(0)))
}

fn fold_logs(e: &Expr) -> Expr {
    match e {
        Expr::Pow(base, t)
            if **base == Expr::constant(crate::ast::MathConst::E)
                && eval::equivalent(t, &Expr::int(0)) =>
        {
            Expr::int(1)
        }
        Expr::Add(items) => add(items.iter().map(fold_logs).collect()),
        Expr::Mul(items) => mul(items.iter().map(fold_logs).collect()),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            let argument = if let Expr::Func(FuncKind::Abs, v) = &args[0]
                && let [inner] = v.as_slice()
            {
                inner
            } else {
                &args[0]
            };
            if eval::equivalent(argument, &Expr::int(1)) {
                return Expr::int(0);
            }
            e.clone()
        }
        _ => e.clone(),
    }
}
