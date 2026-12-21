//! Independent TCB verification for generalized inside-out FTC iterated integral steps.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, Constraint, Domain, Expr, FuncKind, Obligation, Step, StepDetail, SubProofRole,
};

use super::super::{calc_deriv_equiv, diff, domain_check, exact_eval, trig_equiv};
use super::{Ctx, split};

#[path = "calc_verify_iterated_coords.rs"]
mod coords;

pub(super) fn verify(ctx: &Ctx<'_>, step: &Step) -> Option<bool> {
    if let Some(ok) = coords::verify_coord_step(ctx, step) {
        return Some(ok);
    }
    if !original_params_justified(ctx) {
        return Some(false);
    }
    let mut before = &step.before;
    let mut after = &step.after;
    let mut domain = ctx.active_domain.clone();
    let mut outer_axes = 0usize;
    while let (Some((lhs, b)), Some((rhs, c))) = (split(before), split(after)) {
        if lhs != rhs || outer_axes >= 2 {
            return Some(false);
        }
        domain.insert(Constraint::Positive(Expr::Symbol(lhs.var.clone())));
        before = b;
        after = c;
        outer_axes += 1;
    }
    if step.obligation == Obligation::FtcEvalBar {
        return verify_bar_step(before, after, &domain, step);
    }
    verify_eval_step(ctx, before, after, &domain, outer_axes == 0, step)
}

fn original_params_justified(ctx: &Ctx<'_>) -> bool {
    let Some((outer, mut body)) = split(ctx.original_problem) else {
        return false;
    };
    let mut bound = BTreeSet::from([outer.var.clone()]);
    let mut params = BTreeSet::new();
    for s in outer.lo.free_symbols().union(&outer.hi.free_symbols()) {
        params.insert(s.clone());
    }
    while let Some((ax, inner)) = split(body) {
        if !bound.insert(ax.var.clone()) {
            return false;
        }
        for s in ax.lo.free_symbols().union(&ax.hi.free_symbols()) {
            if !bound.contains(s) {
                params.insert(s.clone());
            }
        }
        body = inner;
    }
    if bound.len() < 2 {
        return false;
    }
    // Every free parameter in the region bounds must be justified as Positive in active_domain.
    params.into_iter().all(|p| {
        ctx.active_domain
            .constraints
            .contains(&Constraint::Positive(Expr::Symbol(p)))
    })
}

fn verify_bar_step(before: &Expr, after: &Expr, domain: &Domain, step: &Step) -> Option<bool> {
    let (axis, body) = split(before)?;
    let Expr::EvalBar {
        body: prim,
        var: Some(v),
        lower,
        upper,
    } = after
    else {
        return Some(false);
    };
    if axis.var != v || axis.lo != lower.as_ref() || axis.hi != upper.as_ref() {
        return Some(false);
    }
    let Some(StepDetail::SubProof(p)) = &step.detail else {
        return Some(false);
    };
    let problem = Expr::integral(body.clone(), Some(v.clone()), None);
    let subproof_ok = p.role == SubProofRole::DefinitePrimitive
        && p.problem == problem
        && p.domain == *domain
        && matches!(&p.answer, Answer::Antiderivative { expr, var, .. } if expr == prim.as_ref() && var == v);
    if !subproof_ok {
        return Some(false);
    }
    let Ok(deriv) = diff::differentiate(prim, v) else {
        return Some(false);
    };
    let mut diff_dom = domain.clone();
    diff_dom.insert(Constraint::Positive(Expr::Symbol(v.clone())));
    let deriv_norm = fold_pos_powers(&deriv, &diff_dom);
    let body_norm = fold_pos_powers(body, &diff_dom);
    let deriv_ok = trig_equiv::equivalent(&deriv_norm, &body_norm)
        || calc_deriv_equiv::equivalent_in_domain(&deriv_norm, &body_norm, domain)
        || calc_deriv_equiv::equivalent_in_domain(&deriv_norm, &body_norm, &diff_dom)
        || super::super::trig_equiv_norm::puiseux_equiv(&deriv_norm, &body_norm);
    Some(deriv_ok)
}

fn is_pos_sym(expr: &Expr, dom: &Domain) -> Option<crate::ast::SymbolId> {
    if let Expr::Symbol(s) = expr
        && dom
            .constraints
            .contains(&Constraint::Positive(expr.clone()))
    {
        return Some(s.clone());
    }
    None
}

fn fold_pos_powers(expr: &Expr, dom: &Domain) -> Expr {
    let half = crate::num::Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok();
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = fold_pos_powers(&args[0], dom);
            if inner == Expr::int(1) {
                return Expr::int(1);
            }
            if is_pos_sym(&inner, dom).is_some() {
                return Expr::pow(inner, Expr::rat(1, 2));
            }
            if let Expr::Mul(xs) = &inner
                && xs.len() == 2
                && let Some(idx) = xs.iter().position(|x| {
                    matches!(x, Expr::Pow(b, e)
                        if exact_eval::constant_rational(e) == Some(crate::num::Rat::from_i64(-1))
                        && is_pos_sym(b, dom).is_some())
                })
                && let Expr::Pow(den, _) = &xs[idx]
                && is_pos_sym(&xs[1 - idx], dom).is_some()
            {
                return Expr::mul(vec![
                    Expr::pow(xs[1 - idx].clone(), Expr::rat(1, 2)),
                    Expr::pow(den.as_ref().clone(), Expr::rat(-1, 2)),
                ]);
            }
            Expr::func(FuncKind::Sqrt, vec![inner])
        }
        Expr::Pow(b, e) => {
            let b = fold_pos_powers(b, dom);
            let e = fold_pos_powers(e, dom);
            if let Expr::Pow(inner, inner_e) = &b
                && is_pos_sym(inner, dom).is_some()
                && let (Some(r1), Some(r2)) = (
                    exact_eval::constant_rational(inner_e),
                    exact_eval::constant_rational(&e),
                )
                && let Ok(prod) = r1.checked_mul(&r2)
            {
                return Expr::pow(
                    inner.as_ref().clone(),
                    super::super::numeric_eval::rat_expr(&prod),
                );
            }
            if exact_eval::constant_rational(&e) == half && is_pos_sym(&b, dom).is_none() {
                return Expr::func(FuncKind::Sqrt, vec![b]);
            }
            Expr::pow(b, e)
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| fold_pos_powers(x, dom)).collect()),
        Expr::Mul(xs) => {
            let mapped: Vec<Expr> = xs.iter().map(|x| fold_pos_powers(x, dom)).collect();
            combine_pos_sym_powers(mapped, dom)
        }
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| fold_pos_powers(x, dom)).collect()),
        other => other.clone(),
    }
}

fn combine_pos_sym_powers(factors: Vec<Expr>, dom: &Domain) -> Expr {
    let mut flat = Vec::new();
    for f in factors {
        match f {
            Expr::Mul(xs) => flat.extend(xs),
            other => flat.push(other),
        }
    }
    let mut powers: std::collections::BTreeMap<crate::ast::SymbolId, crate::num::Rat> =
        std::collections::BTreeMap::new();
    let mut rest = Vec::new();
    for f in flat {
        if let Some(s) = is_pos_sym(&f, dom) {
            let prev = powers.remove(&s).unwrap_or_else(crate::num::Rat::zero);
            if let Ok(next) = prev.checked_add(&crate::num::Rat::one()) {
                powers.insert(s, next);
            } else {
                rest.push(f);
            }
        } else if let Expr::Pow(b, e) = &f
            && let Some(s) = is_pos_sym(b, dom)
            && let Some(r) = exact_eval::constant_rational(e)
        {
            let prev = powers.remove(&s).unwrap_or_else(crate::num::Rat::zero);
            if let Ok(next) = prev.checked_add(&r) {
                powers.insert(s, next);
            } else {
                rest.push(f);
            }
        } else {
            rest.push(f);
        }
    }
    for (s, exp) in powers {
        if exp.is_zero() {
            continue;
        }
        let sym = Expr::Symbol(s);
        if exp.is_one() {
            rest.push(sym);
        } else {
            rest.push(Expr::pow(sym, super::super::numeric_eval::rat_expr(&exp)));
        }
    }
    match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    }
}

fn verify_eval_step(
    ctx: &Ctx<'_>,
    before: &Expr,
    after: &Expr,
    domain: &Domain,
    is_final: bool,
    step: &Step,
) -> Option<bool> {
    let Expr::EvalBar {
        body: prim,
        var: Some(v),
        lower,
        upper,
    } = before
    else {
        return Some(false);
    };
    if is_final {
        if step.obligation != Obligation::DefiniteIntegralCheck
            || !ctx
                .answer
                .is_none_or(|ans| matches!(ans, Answer::Expr(e) if e == after))
        {
            return Some(false);
        }
    } else if !matches!(step.obligation, Obligation::IntegralStep { subst: None }) {
        return Some(false);
    }
    let f_hi = domain_check::substitute_expr(prim, v, upper);
    let f_lo = domain_check::substitute_expr(prim, v, lower);
    let diff_expr = fold_pos_powers(
        &eval_special_trig_exp(
            &Expr::add(vec![f_hi, Expr::mul(vec![Expr::int(-1), f_lo])]),
            domain,
        ),
        domain,
    );
    let after_norm = fold_pos_powers(after, domain);
    if has_negative_const_sqrt(&diff_expr) {
        return Some(false);
    }
    let equiv = trig_equiv::equivalent(&diff_expr, &after_norm)
        || calc_deriv_equiv::equivalent_in_domain(&diff_expr, &after_norm, domain)
        || super::super::eval::eval_diff_is_zero(&diff_expr, &after_norm)
        || super::super::trig_equiv_norm::puiseux_equiv(&diff_expr, &after_norm);
    Some(equiv)
}

fn eval_special_trig_exp(expr: &Expr, dom: &Domain) -> Expr {
    match expr {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
            eval_special_trig(*k, eval_special_trig_exp(&args[0], dom))
        }
        Expr::Pow(b, e) => eval_special_pow(
            eval_special_trig_exp(b, dom),
            eval_special_trig_exp(e, dom),
            dom,
        ),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| eval_special_trig_exp(x, dom)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| eval_special_trig_exp(x, dom)).collect()),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| eval_special_trig_exp(x, dom)).collect(),
        ),
        other => other.clone(),
    }
}

fn eval_special_trig(k: FuncKind, a: Expr) -> Expr {
    let pi_half = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::Const(crate::ast::MathConst::Pi),
    ]);
    let pi_quarter = Expr::mul(vec![
        Expr::rat(1, 4),
        Expr::Const(crate::ast::MathConst::Pi),
    ]);
    if super::super::eval::eval_diff_is_zero(&a, &Expr::int(0)) {
        return if k == FuncKind::Sin {
            Expr::int(0)
        } else {
            Expr::int(1)
        };
    }
    if trig_equiv::equivalent(&a, &pi_half) {
        return if k == FuncKind::Sin {
            Expr::int(1)
        } else {
            Expr::int(0)
        };
    }
    if trig_equiv::equivalent(&a, &pi_quarter) {
        return Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
        ]);
    }
    Expr::func(k, vec![a])
}

fn eval_special_pow(b: Expr, e: Expr, dom: &Domain) -> Expr {
    if matches!(b, Expr::Const(crate::ast::MathConst::E)) {
        if super::super::eval::eval_diff_is_zero(&e, &Expr::int(0)) {
            return Expr::int(1);
        }
        if super::super::eval::eval_diff_is_zero(&e, &Expr::int(1)) {
            return Expr::Const(crate::ast::MathConst::E);
        }
    }
    if let Some(r) = exact_eval::constant_rational(&e) {
        if r.is_positive() && super::super::eval::eval_diff_is_zero(&b, &Expr::int(0)) {
            return Expr::int(0);
        }
        if super::super::eval::eval_diff_is_zero(&b, &Expr::int(1)) {
            return Expr::int(1);
        }
        if r.denom() == crate::num::Int::from_i64(2)
            && let Some(base_pos) = extract_pos_square(&b, dom)
        {
            return Expr::pow(base_pos, Expr::Int(r.numer()));
        }
    }
    Expr::pow(b, e)
}

fn extract_pos_square(expr: &Expr, dom: &Domain) -> Option<Expr> {
    if let Expr::Pow(u, e) = expr
        && exact_eval::constant_rational(e) == Some(crate::num::Rat::from_i64(2))
        && dom
            .constraints
            .contains(&Constraint::Positive(u.as_ref().clone()))
    {
        return Some(u.as_ref().clone());
    }
    // Also handle `y^2 - 0^2` -> `y^2` via polynomial normalization.
    let mp = crate::poly::multivar::MultiPoly::from_expr(expr).ok()??;
    if mp.terms().len() == 1
        && let Some((mono, c)) = mp.terms().iter().next()
        && c.is_one()
        && mono.len() == 1
        && let Some((sym, 2)) = mono.iter().next()
    {
        let u = Expr::Symbol(sym.clone());
        if dom.constraints.contains(&Constraint::Positive(u.clone())) {
            return Some(u);
        }
    }
    None
}

fn has_negative_const_sqrt(expr: &Expr) -> bool {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [arg] = args.as_slice()
        && let Some(val) = exact_eval::constant_expr_value(arg)
        && val.sign_real().ok() == Some(core::cmp::Ordering::Less)
    {
        return true;
    }
    expr.any_child(has_negative_const_sqrt)
}
