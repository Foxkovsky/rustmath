//! Independent TCB verifier for trigonometric systems
//! (`Obligation::NonlinearSystemProof`): verifies 2..=3 variable `SolutionTuples`
//! via multi-point independent evaluation + guards, and `NoSolution` via exact
//! contradiction only.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Answer, BaseSet, Confidence, Constraint, Expr, RelOp, Step, StepKind, SymbolId, VerifyFailure,
};

use super::super::chain_equiv::chain_equiv;
use super::super::domain_check::intrinsic_only;
use super::super::eval;
use super::super::obligations::VerificationContext;
use super::super::trig_equiv::equivalent;
use super::bounds::impossible;
use super::util::{
    EQ_TOL, POLE_TOL, tcb_eval_env, tcb_guards, tcb_guards_hold_env, tcb_has_trig_or_inv,
    tcb_holds_f64,
};
use crate::canon::surd::QuadSurd as Q;

/// Verifies trigonometric systems under `Obligation::NonlinearSystemProof`.
/// Returns `None` when the step is not verified here so other verifiers run.
pub(crate) fn check_system(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::System(items) = ctx.original_problem else {
        return None;
    };
    if !(2..=6).contains(&items.len())
        || !(1..=3).contains(&ctx.target_vars.len())
        || !items.iter().all(|e| matches!(e, Expr::Rel(..)))
        || !tcb_has_trig_or_inv(ctx.original_problem)
    {
        return None;
    }
    if ctx.active_domain.base_set != BaseSet::Real
        || step.kind != StepKind::Conclusion
        || !chain_equiv(&step.before, ctx.original_problem)
        || !intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    let expected: BTreeSet<SymbolId> = ctx.original_problem.free_symbols();
    if expected.len() != ctx.target_vars.len() || !expected.iter().eq(ctx.target_vars.iter()) {
        return None;
    }
    let (eqs, ineqs) = split_sys_rels(items)?;
    match ctx.answer {
        Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness: crate::ast::Completeness::SoundOnly,
        }) if ctx.target_vars.len() >= 2 => verify_sys_tuples(
            ctx.original_problem,
            vars,
            ctx.target_vars,
            tuples,
            &eqs,
            &ineqs,
        ),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => verify_sys_no_solution(ctx.original_problem, ctx.target_vars, &eqs),
        _ => None,
    }
}

fn split_sys_rels(items: &[Expr]) -> Option<(Vec<&Expr>, Vec<&Expr>)> {
    let (mut eqs, mut ineqs) = (Vec::new(), Vec::new());
    for item in items {
        match item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq, _, _) => {
                ineqs.push(item);
            }
            _ => return None,
        }
    }
    (!eqs.is_empty()).then_some((eqs, ineqs))
}

fn verify_sys_tuples(
    problem: &Expr,
    vars: &[SymbolId],
    target_vars: &[SymbolId],
    tuples: &[BTreeMap<SymbolId, Expr>],
    eqs: &[&Expr],
    ineqs: &[&Expr],
) -> Option<Result<Confidence, VerifyFailure>> {
    if vars != target_vars || tuples.is_empty() || tuples.len() > 64 {
        return None;
    }
    let guards = tcb_guards(problem);
    let mut all_exact_finite = true;
    for (i, tup) in tuples.iter().enumerate() {
        if tup.len() != vars.len() || vars.iter().any(|v| !tup.contains_key(v)) {
            return None;
        }
        if tuples[..i].contains(tup) {
            return None;
        }
        let params: Vec<SymbolId> = tup
            .values()
            .flat_map(Expr::free_symbols)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if params.iter().any(|p| vars.contains(p)) || params.len() > 2 {
            return None;
        }
        if !params.is_empty() || !ineqs.is_empty() || !check_tuple_exact(tup, eqs) {
            all_exact_finite = false;
        }
        if !check_tuple_samples(tup, vars, &params, eqs, ineqs, &guards) {
            return None;
        }
    }
    Some(Ok(if all_exact_finite {
        Confidence::Proved
    } else {
        Confidence::Numeric
    }))
}

fn check_tuple_exact(tup: &BTreeMap<SymbolId, Expr>, eqs: &[&Expr]) -> bool {
    eqs.iter().all(|eq| {
        let Expr::Rel(RelOp::Eq, l, r) = *eq else {
            return false;
        };
        let ls = sub_map_tcb(l, tup);
        let rs = sub_map_tcb(r, tup);
        equivalent(&ls, &rs)
    })
}

fn sub_map_tcb(e: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    e.rewrite_scalar(&mut |node| {
        if let Expr::Symbol(s) = node {
            map.get(s).cloned()
        } else {
            None
        }
    })
}

fn check_tuple_samples(
    tup: &BTreeMap<SymbolId, Expr>,
    vars: &[SymbolId],
    params: &[SymbolId],
    eqs: &[&Expr],
    ineqs: &[&Expr],
    guards: &BTreeSet<Constraint>,
) -> bool {
    let samples: Vec<Vec<f64>> = match params.len() {
        0 => vec![vec![]],
        1 => vec![vec![-2.0], vec![-1.0], vec![0.0], vec![1.0], vec![2.0]],
        _ => vec![
            vec![-1.0, -1.0],
            vec![-1.0, 0.0],
            vec![0.0, 0.0],
            vec![1.0, 0.0],
            vec![0.0, 1.0],
            vec![1.0, 1.0],
            vec![1.0, -1.0],
        ],
    };
    for vals in samples {
        let mut p_env = BTreeMap::new();
        for (p, &v) in params.iter().zip(&vals) {
            p_env.insert(p.clone(), v);
        }
        let mut v_env = BTreeMap::new();
        for v in vars {
            let Some(expr) = tup.get(v) else { return false };
            let Some(val) = tcb_eval_env(expr, &p_env, 0) else {
                return false;
            };
            v_env.insert(v.clone(), val);
        }
        if !tcb_guards_hold_env(guards, &v_env) {
            return false;
        }
        if !eval_sys_rels(eqs, ineqs, &v_env) {
            return false;
        }
    }
    true
}

fn eval_sys_rels(eqs: &[&Expr], ineqs: &[&Expr], env: &BTreeMap<SymbolId, f64>) -> bool {
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = *eq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (tcb_eval_env(l, env, 0), tcb_eval_env(r, env, 0)) else {
            return false;
        };
        if (lv - rv).abs() > EQ_TOL * (1.0 + lv.abs().max(rv.abs())) {
            return false;
        }
    }
    for ineq in ineqs {
        let Expr::Rel(op, l, r) = *ineq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (tcb_eval_env(l, env, 0), tcb_eval_env(r, env, 0)) else {
            return false;
        };
        let tol = if matches!(op, RelOp::Lt | RelOp::Gt | RelOp::Neq) {
            POLE_TOL
        } else {
            EQ_TOL
        };
        if !tcb_holds_f64(*op, lv, rv, tol) {
            return false;
        }
    }
    true
}

fn verify_sys_no_solution(
    problem: &Expr,
    vars: &[SymbolId],
    eqs: &[&Expr],
) -> Option<Result<Confidence, VerifyFailure>> {
    let empty = match vars {
        [var] => impossible(problem, var),
        [_, _] if eqs.len() == 2 => prove_2var_linear_contradiction(eqs[0], eqs[1], vars)?,
        _ => false,
    };
    empty.then_some(Ok(Confidence::Proved))
}

/// A contradiction in an affine relaxation remains a contradiction when
/// the two atoms are dependent. A feasible relaxation proves nothing.
fn prove_2var_linear_contradiction(eq1: &Expr, eq2: &Expr, vars: &[SymbolId]) -> Option<bool> {
    let (u, v) = find_two_trig_atoms(eq1, eq2, vars)?;
    let (a, b, c) = coefficients(eq1, &u, &v)?;
    let (d, e, f) = coefficients(eq2, &u, &v)?;
    let det = |a: &Q, b: &Q, d: &Q, e: &Q| {
        a.checked_mul(e)
            .ok()?
            .checked_sub(&b.checked_mul(d).ok()?)
            .ok()
    };
    let den = det(&a, &b, &d, &e)?;
    let du = det(&b, &c, &e, &f)?;
    let dv = det(&c, &a, &f, &d)?;
    if den.is_zero() {
        return Some(
            !du.is_zero()
                || !dv.is_zero()
                || (a.is_zero() && b.is_zero() && !c.is_zero())
                || (d.is_zero() && e.is_zero() && !f.is_zero()),
        );
    }
    let limit = den.checked_pow(2).ok()?;
    let outside = |n: &Q| Some(n.checked_pow(2).ok()?.cmp_real(&limit).ok()?.is_gt());
    Some((is_unit_bounded(&u) && outside(&du)?) || (is_unit_bounded(&v) && outside(&dv)?))
}

fn is_unit_bounded(e: &Expr) -> bool {
    matches!(e, Expr::Func(crate::ast::FuncKind::Sin | crate::ast::FuncKind::Cos, a) if a.len() == 1)
}

fn find_two_trig_atoms(eq1: &Expr, eq2: &Expr, vars: &[SymbolId]) -> Option<(Expr, Expr)> {
    let mut atoms = Vec::new();
    collect_sys_atoms(eq1, vars, &mut atoms);
    collect_sys_atoms(eq2, vars, &mut atoms);
    (atoms.len() == 2).then(|| (atoms[0].clone(), atoms[1].clone()))
}

fn collect_sys_atoms(e: &Expr, vars: &[SymbolId], out: &mut Vec<Expr>) {
    match e {
        Expr::Func(k, a)
            if super::util::tcb_is_circ(*k) && a.len() == 1 && !a[0].free_symbols().is_empty() =>
        {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
        Expr::Symbol(s) if vars.contains(s) => {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_sys_atoms(x, vars, out));
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            collect_sys_atoms(b, vars, out);
            collect_sys_atoms(ex, vars, out);
        }
        _ => {}
    }
}

fn coefficients(eq: &Expr, u: &Expr, v: &Expr) -> Option<(Q, Q, Q)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let (su, sv) = (SymbolId::new("__tcb_u"), SymbolId::new("__tcb_v"));
    let names = eq.free_symbols();
    if names.contains(&su) || names.contains(&sv) {
        return None;
    }
    let rewrite = |expr: &Expr| {
        let p = expr.rewrite_scalar(&mut |x| {
            if x == u {
                Some(Expr::Symbol(su.clone()))
            } else if x == v {
                Some(Expr::Symbol(sv.clone()))
            } else {
                None
            }
        });
        crate::verify::trig_v43_interval_verify::simplify_const(&p, 0)
    };
    let mut p = eval::difference(&rewrite(l), &rewrite(r)).ok()??;
    let mut take = |key| p.remove(&key).unwrap_or_else(eval::zero_surd);
    let a = take(BTreeMap::from([(su, 1)]));
    let b = take(BTreeMap::from([(sv, 1)]));
    let c = take(BTreeMap::new());
    p.is_empty().then_some((a, b, c))
}
