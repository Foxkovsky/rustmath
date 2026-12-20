//! Extended exponential-logarithmic equation reductions:
//! 1. Exponential-log cancellation `b^{k + c*log_{b'}(u) + rest} -> b^k * u^{c*alpha} * b^{rest}`
//!    (including variable bases `x^{log_{x^2}(u)} -> sqrt(u)`).
//! 2. Single log-atom substitution `E(log_B(f(x))) = 0` -> `prod_j (f(x) - B^{t_j}) = 0`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, InjectiveKind,
    MathConst, MethodId, Obligation, Opts, RelOp, Report, Root, RuleId, Solution, Step, StepKind,
    SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::verify::verify;

use super::exp_subst_common::{
    const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::poly_extract::rat_expr;

fn make_step(
    rule: &str,
    before: Expr,
    after: Expr,
    obligation: Obligation,
    args: Vec<Expr>,
    kind: StepKind,
) -> Step {
    Step {
        rule: RuleId::new(rule),
        before,
        after,
        obligation,
        confidence: Confidence::Proved,
        args,
        kind,
        detail: None,
        substeps: Vec::new(),
    }
}

pub(super) fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

pub(super) fn strip_var_power(expr: &Expr) -> (Expr, i64) {
    if let Expr::Pow(b, e) = expr
        && let Some(k) = eval_const_rat(e)
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .filter(|&k| (1..=4).contains(&k))
    {
        return (b.as_ref().clone(), k);
    }
    (expr.clone(), 1)
}

pub(super) fn base_log_ratio(
    outer_base: &Expr,
    log_base: &Expr,
    var: &SymbolId,
) -> Option<(Rat, Vec<Constraint>)> {
    if !outer_base.free_symbols().contains(var) && !log_base.free_symbols().contains(var) {
        if matches!(outer_base, Expr::Const(MathConst::E))
            && matches!(log_base, Expr::Const(MathConst::E))
        {
            return Some((Rat::one(), Vec::new()));
        }
        let ob = const_base_primes(outer_base)?;
        let lb = const_base_primes(log_base)?;
        if ob.is_empty() || lb.is_empty() {
            return None;
        }
        let ratio = vec_ratio(&ob, &lb)?;
        return (!ratio.is_zero()).then_some((ratio, Vec::new()));
    }
    let (v1, p1) = strip_var_power(outer_base);
    let (v2, p2) = strip_var_power(log_base);
    if canon(&v1).ok()? != canon(&v2).ok()? {
        return None;
    }
    let ratio = Rat::new(Int::from_i64(p1), Int::from_i64(p2)).ok()?;
    let guards = vec![
        Constraint::positive(v1.clone()),
        Constraint::non_zero(Expr::add(vec![v1, Expr::int(-1)])),
    ];
    Some((ratio, guards))
}

fn flatten_exp_terms(expr: &Expr, scale: &Rat, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs.iter().try_for_each(|x| flatten_exp_terms(x, scale, out)),
        Expr::Mul(xs) => {
            let (mut coeff, mut add_node, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(r) = eval_const_rat(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if matches!(x, Expr::Add(_)) && add_node.is_none() {
                    add_node = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(a) = add_node
                && rest.is_empty()
            {
                return flatten_exp_terms(a, &coeff, out);
            }
            if rest.is_empty() {
                out.push((coeff, Expr::int(1)));
            } else if rest.len() == 1 {
                out.push((coeff, rest.remove(0)));
            } else {
                out.push((coeff, Expr::mul(rest)));
            }
            Some(())
        }
        _ => {
            if let Some(r) = eval_const_rat(expr) {
                out.push((scale.checked_mul(&r).ok()?, Expr::int(1)));
            } else {
                out.push((scale.clone(), expr.clone()));
            }
            Some(())
        }
    }
}

fn build_arg_power(arg: &Expr, exp: &Rat) -> Option<Expr> {
    let twice = exp.checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = twice
        .is_integer()
        .then(|| twice.numer().to_i64())
        .flatten()?;
    if !(-8..=8).contains(&k2) || k2 == 0 {
        return None;
    }
    if let Some(r) = eval_const_rat(arg) {
        if !r.is_positive() {
            return None;
        }
        if let Some(pv) = rat_prime_vec(&r)
            && let Some(scaled) = scale_vec(&pv, exp)
            && let Some(val) = vec_to_const_rat(&scaled)
        {
            return Some(rat_expr(&val));
        }
    }
    if k2 % 2 == 0 {
        let k = k2 / 2;
        return Some(if k == 1 {
            arg.clone()
        } else {
            Expr::pow(arg.clone(), Expr::int(k))
        });
    }
    let sqrt_arg = Expr::func(FuncKind::Sqrt, vec![arg.clone()]);
    if k2 == 1 {
        Some(sqrt_arg)
    } else if k2 == -1 {
        Some(Expr::pow(sqrt_arg, Expr::int(-1)))
    } else {
        Some(Expr::pow(sqrt_arg, Expr::int(k2)))
    }
}

pub(super) fn push_unique(guards: &mut Vec<Constraint>, g: Constraint) {
    if !guards.contains(&g) {
        guards.push(g);
    }
}

fn rewrite_exp_log(
    expr: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    changed: &mut bool,
) -> Expr {
    match expr {
        Expr::Pow(base, exp) => {
            let nb = rewrite_exp_log(base, var, guards, changed);
            let ne = rewrite_exp_log(exp, var, guards, changed);
            if let Some(simplified) = simplify_pow_with_logs(&nb, &ne, var, guards) {
                *changed = true;
                return simplified;
            }
            Expr::pow(nb, ne)
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| rewrite_exp_log(x, var, guards, changed))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| rewrite_exp_log(x, var, guards, changed))
                .collect(),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_exp_log(x, var, guards, changed))
                .collect(),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            rewrite_exp_log(a, var, guards, changed),
            rewrite_exp_log(b, var, guards, changed),
        ),
        _ => expr.clone(),
    }
}

fn finalize_pow_factors(
    base: &Expr,
    const_exp: &Rat,
    var: &SymbolId,
    mut rem_terms: Vec<Expr>,
    mut factors: Vec<Expr>,
) -> Expr {
    if !const_exp.is_zero() {
        if !base.free_symbols().contains(var)
            && let Some(bp) = const_base_primes(base)
            && let Some(sc) = scale_vec(&bp, const_exp)
            && let Some(val) = vec_to_const_rat(&sc)
        {
            factors.push(rat_expr(&val));
        } else {
            rem_terms.push(rat_expr(const_exp));
        }
    }
    if !rem_terms.is_empty() {
        let rem = if rem_terms.len() == 1 {
            rem_terms.remove(0)
        } else {
            Expr::add(rem_terms)
        };
        factors.push(Expr::pow(base.clone(), rem));
    }
    let prod = match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    };
    canon(&prod).unwrap_or(prod)
}

fn simplify_pow_with_logs(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    let mut terms = Vec::new();
    flatten_exp_terms(exp, &Rat::one(), &mut terms)?;
    let (mut factors, mut rem_terms, mut const_exp, mut did_cancel) =
        (Vec::new(), Vec::new(), Rat::zero(), false);
    let mut local_guards = Vec::new();
    for (c, item) in terms {
        if item == Expr::int(1) {
            const_exp = const_exp.checked_add(&c).ok()?;
            continue;
        }
        if let Some((arg, log_base)) = log_parts(&item)
            && let Some((ratio, base_guards)) = base_log_ratio(base, &log_base, var)
        {
            let pow_expr = build_arg_power(arg, &c.checked_mul(&ratio).ok()?)?;
            if arg.free_symbols().contains(var) {
                push_unique(&mut local_guards, Constraint::positive(arg.clone()));
            } else if eval_const_rat(arg).is_none_or(|r| !r.is_positive()) {
                return None;
            }
            base_guards
                .into_iter()
                .for_each(|bg| push_unique(&mut local_guards, bg));
            factors.push(pow_expr);
            did_cancel = true;
            continue;
        }
        rem_terms.push(if c.is_one() {
            item
        } else {
            Expr::mul(vec![rat_expr(&c), item])
        });
    }
    if !did_cancel {
        return None;
    }
    local_guards
        .into_iter()
        .for_each(|g| push_unique(guards, g));
    Some(finalize_pow_factors(
        base, &const_exp, var, rem_terms, factors,
    ))
}

fn filter_candidates(
    candidates: Vec<Root>,
    mut discarded: Vec<Expr>,
    domain: &Domain,
    input: &Expr,
    var: &SymbolId,
) -> Option<(Vec<Root>, Vec<Expr>)> {
    let mut kept = Vec::new();
    for root in candidates {
        let pt = QuadSurd::try_from_expr(&root.expr).ok()??;
        if crate::verify::violated_constraint(domain, input, var, &pt).is_none() {
            if !kept.iter().any(|prev: &Root| prev.expr == root.expr) {
                kept.push(root);
            }
        } else if !discarded.contains(&root.expr) {
            discarded.push(root.expr);
        }
    }
    Some((kept, discarded))
}

fn extract_inner_answer(inner: &Solution) -> Option<(Vec<Root>, Vec<Expr>, Completeness)> {
    match &inner.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let mut disc = Vec::new();
            for s in &inner.steps {
                if let Obligation::DomainFilter { discarded } = &s.obligation {
                    disc.extend(discarded.iter().cloned());
                }
            }
            Some((roots.clone(), disc, *completeness))
        }
        Answer::NoSolution { .. } => Some((Vec::new(), Vec::new(), Completeness::Complete)),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn wrap_reduced_solution(
    input: &Expr,
    reduced: Expr,
    var: SymbolId,
    inner: Solution,
    guards: Vec<Constraint>,
    rule: &str,
    injective: InjectiveKind,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let (candidates, inner_disc, inner_comp) = extract_inner_answer(&inner)?;
    let mut domain = Domain::real();
    domain.constraints.extend(guards);
    domain.constraints.extend(inner.domain.constraints);
    let (kept, discarded) = filter_candidates(candidates, inner_disc, &domain, input, &var)?;
    let mut steps = Vec::with_capacity(inner.steps.len() + 2);
    steps.push(make_step(
        rule,
        input.clone(),
        reduced.clone(),
        Obligation::ApplyInjective { kind: injective },
        Vec::new(),
        StepKind::Transform,
    ));
    steps.extend(
        inner
            .steps
            .into_iter()
            .filter(|s| s.kind == StepKind::Transform),
    );
    let last_expr = steps.last().map_or_else(|| reduced, |s| s.after.clone());
    let (answer, final_ob) = if kept.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            Answer::RootSet {
                roots: kept,
                completeness: inner_comp,
            },
            Obligation::DomainFilter {
                discarded: discarded.clone(),
            },
        )
    };
    steps.push(make_step(
        "kernel_filter_domain_roots",
        last_expr.clone(),
        last_expr,
        final_ob,
        discarded,
        StepKind::Conclusion,
    ));
    let sol = Solution {
        problem: input.clone(),
        method,
        steps,
        answer,
        domain,
        confidence: Confidence::Proved,
        alternatives: Vec::new(),
        alternative_eligible_count: 0,
        target_vars: vec![var],
    };
    let rep = verify(&sol);
    rep.passed().then_some((sol, rep))
}

fn try_exp_log_cancel(input: &Expr, var: &SymbolId, opts: &Opts) -> Option<(Solution, Report)> {
    let mut guards = Vec::new();
    let mut changed = false;
    let simplified = rewrite_exp_log(input, var, &mut guards, &mut changed);
    if !changed || simplified == *input {
        return None;
    }
    let (inner, _) = super::api::solve_with_report(&simplified, opts).ok()?;
    wrap_reduced_solution(
        input,
        simplified,
        var.clone(),
        inner,
        guards,
        "exp_eq_same_base",
        InjectiveKind::ExpSameBase,
        MethodId::ExponentialEqStandard,
    )
}

fn try_log_lift(input: &Expr, var: &SymbolId, opts: &Opts) -> Option<(Solution, Report)> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return None;
    };
    let (arg, base) = log_parts(left)?;
    if base.free_symbols().contains(var) || !arg.free_symbols().contains(var) {
        return None;
    }
    if super::log_atom_subst::find_innermost_var_log(right, var).is_some() {
        return None;
    }
    let lifted = Expr::rel(
        RelOp::Eq,
        arg.clone(),
        Expr::pow(base, right.as_ref().clone()),
    );
    let (inner, _) = super::api::solve_with_report(&lifted, opts).ok()?;
    wrap_reduced_solution(
        input,
        lifted,
        var.clone(),
        inner,
        vec![Constraint::positive(arg.clone())],
        "log_eq_exponentiate",
        InjectiveKind::LogLift,
        MethodId::LogarithmicEqStandard,
    )
}

/// Fallback solver for exponential-log cancellation and single-log-atom equations.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() || !matches!(input, Expr::Rel(RelOp::Eq, _, _)) {
        return Ok(None);
    }
    let syms = input.free_symbols();
    if syms.len() != 1 {
        return Ok(None);
    }
    let Some(var) = syms.into_iter().next() else {
        return Ok(None);
    };
    if let Some(t) = opts.target_var()
        && *t != var
    {
        return Ok(None);
    }
    if let Some(res) = try_exp_log_cancel(input, &var, opts) {
        return Ok(Some(res));
    }
    if let Some(res) = try_log_lift(input, &var, opts) {
        return Ok(Some(res));
    }
    if let Some(res) = super::log_atom_subst::try_single_log_atom(input, &var, opts) {
        return Ok(Some(res));
    }
    Ok(None)
}
