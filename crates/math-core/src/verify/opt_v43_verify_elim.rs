//! Verify triangular substitutions and nonzero progression ratios.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::poly::MultiPoly;

use super::super::{diff, domain_check};

use super::multivar_cert::{decode_multivar_claim, witness_feasible};
use super::parse::{MultivarOpt, OptBounds, OptDomain, UnivarOpt};

/// Verifies elimination-based constrained multivariable optimization problems.
pub(super) fn verify_multivar_elim(mv: &MultivarOpt, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Some((val, env)) = decode_multivar_claim(mv, claimed, step_args) else {
        return false;
    };
    let expanded = expand_eval_where_derivs_mv(mv);
    if !witness_feasible(&expanded, &env, &val) {
        return false;
    }
    verify_direct_subst_elim(&expanded, &val, &env) || verify_arith_geom_elim(&expanded, &val, &env)
}

fn expand_eval_where_derivs_mv(mv: &MultivarOpt) -> MultivarOpt {
    let eqs_raw: Vec<Expr> = mv.eqs.iter().map(expand_derivs_in).collect();
    let ineqs: Vec<Expr> = mv.ineqs.iter().map(expand_derivs_in).collect();
    let neqs: Vec<Expr> = mv.neqs.iter().map(expand_derivs_in).collect();
    let obj = expand_derivs_in(&mv.obj);
    let eqs = eqs_raw
        .iter()
        .enumerate()
        .filter(|(i, e)| !is_unused_tuple_label(e, *i, &eqs_raw, &ineqs, &neqs, &obj))
        .map(|(_, e)| e.clone())
        .collect();
    MultivarOpt {
        kind: mv.kind,
        vars: mv.vars.clone(),
        eqs,
        ineqs,
        neqs,
        obj,
    }
}

fn is_unused_tuple_label(
    eq: &Expr,
    idx: usize,
    eqs: &[Expr],
    ineqs: &[Expr],
    neqs: &[Expr],
    obj: &Expr,
) -> bool {
    if !is_tuple_assignment(eq) {
        return false;
    }
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return false;
    };
    let Expr::Symbol(sym) = l.as_ref() else {
        return false;
    };
    let Some(pair) = crate::ast::binders::call_args(r, "tuple_expr", 2) else {
        return false;
    };
    !r.free_symbols().contains(sym)
        && pair
            .iter()
            .all(|v| matches!(MultiPoly::from_expr(v), Ok(Some(_))))
        && !obj.free_symbols().contains(sym)
        && ineqs.iter().all(|e| !e.free_symbols().contains(sym))
        && neqs.iter().all(|e| !e.free_symbols().contains(sym))
        && eqs
            .iter()
            .enumerate()
            .all(|(j, e)| j == idx || !e.free_symbols().contains(sym))
}

fn expand_derivs_in(expr: &Expr) -> Expr {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "eval_where"
        && let [
            Expr::Deriv {
                body,
                var: Some(v),
                order: 1,
            },
            Expr::Rel(RelOp::Eq, l, r),
        ] = args.as_slice()
        && **l == Expr::Symbol(v.clone())
        && let Ok(df) = diff::differentiate(body, v)
    {
        return domain_check::substitute_expr(&df, v, r);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_derivs_in).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_derivs_in).collect()),
        Expr::Pow(b, e) => Expr::pow(expand_derivs_in(b), expand_derivs_in(e)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_derivs_in).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, expand_derivs_in(l), expand_derivs_in(r)),
        Expr::System(xs) => Expr::system(xs.iter().map(expand_derivs_in).collect()),
        other => other.clone(),
    }
}

/// Eliminates triangular equations `v = expr(...)` down to 1 variable, then calls `verify_univar_any`.
fn verify_direct_subst_elim(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    let mut eqs = mv.eqs.clone();
    if eqs.is_empty() {
        return false;
    }
    let mut obj = mv.obj.clone();
    let mut ineqs = mv.ineqs.clone();
    eliminate_triangular(&mut eqs, &mut obj, &mut ineqs, &mv.vars);
    if !eqs.is_empty() {
        return false;
    }
    let syms = obj.free_symbols();
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    let (Some(bounds), Some(w_pt)) = (collect_1d_bounds(&ineqs, &var), env.get(&var)) else {
        return false;
    };
    let opt = UnivarOpt {
        kind: mv.kind,
        var,
        domain: OptDomain::Interval(bounds),
        obj,
    };
    let arg_pts = mv.kind.is_arg().then(|| vec![w_pt.clone()]);
    super::verify_univar_any(&opt, val, w_pt, arg_pts.as_deref())
}

fn eliminate_triangular(
    eqs: &mut Vec<Expr>,
    obj: &mut Expr,
    ineqs: &mut [Expr],
    opt_vars: &[SymbolId],
) {
    for _ in 0..8 {
        let Some(pos) = (0..eqs.len())
            .find_map(|idx| extract_linear_def(&eqs[idx], opt_vars).map(|(s, r)| (idx, s, r)))
        else {
            break;
        };
        let (idx, sym, repl) = pos;
        eqs.remove(idx);
        *obj = domain_check::substitute_expr(obj, &sym, &repl);
        for e in eqs.iter_mut() {
            *e = domain_check::substitute_expr(e, &sym, &repl);
        }
        for r in ineqs.iter_mut() {
            *r = domain_check::substitute_expr(r, &sym, &repl);
        }
    }
}

fn is_tuple_assignment(rel: &Expr) -> bool {
    matches!(
        rel,
        Expr::Rel(RelOp::Eq, l, r)
            if matches!(l.as_ref(), Expr::Symbol(_))
                && matches!(r.as_ref(), Expr::FuncCall { name, .. } if name.as_str() == "tuple_expr")
    )
}

fn extract_linear_def(eq: &Expr, opt_vars: &[SymbolId]) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
        && (!opt_vars.contains(s) || opt_vars.len() > 1)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
        && (!opt_vars.contains(s) || opt_vars.len() > 1)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    let res = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    for sym in res.free_symbols() {
        if !opt_vars.contains(&sym)
            && let Some(sol) = solve_affine_for(&res, &sym)
        {
            return Some((sym, sol));
        }
    }
    None
}

// Only divide by a constant nonzero slope. A nonzero polynomial
// can vanish on a whole component of the original system.
fn solve_affine_for(res: &Expr, sym: &SymbolId) -> Option<Expr> {
    let source = MultiPoly::from_expr(res).ok()??;
    let at = |n| {
        source
            .substitute_var(sym, &MultiPoly::constant(crate::num::Rat::from_i64(n)))
            .ok()
    };
    let offset = at(0)?;
    let delta = at(1)?.checked_sub(&offset).ok()?;
    let slope = delta.as_constant()?;
    let rebuilt = delta
        .checked_mul(&MultiPoly::var(sym.clone()))
        .ok()?
        .checked_add(&offset)
        .ok()?;
    if rebuilt != source {
        return None;
    }
    let value = offset
        .checked_scale(&slope.checked_recip().ok()?.neg_val())
        .ok()?;
    Some(value.to_expr())
}

fn collect_1d_bounds(ineqs: &[Expr], var: &SymbolId) -> Option<OptBounds> {
    let mut bounds = OptBounds::default();
    for rel in ineqs {
        let Expr::Rel(op, l, r) = rel else {
            return None;
        };
        let (val, eff) = match (l.as_ref(), r.as_ref()) {
            (Expr::Symbol(s), c) if s == var && c.free_symbols().is_empty() => (c, *op),
            (c, Expr::Symbol(s)) if s == var && c.free_symbols().is_empty() => (c, op.converse()),
            _ => return None,
        };
        let closed = matches!(eff, RelOp::Ge | RelOp::Le);
        match eff {
            RelOp::Gt | RelOp::Ge => bounds.lo = Some((val.clone(), closed)),
            RelOp::Lt | RelOp::Le => bounds.hi = Some((val.clone(), closed)),
            _ => return None,
        }
    }
    Some(bounds)
}

/// Verifies linear-ratio elimination under non-zero side guard.
fn verify_arith_geom_elim(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    if mv.vars.len() != 3 || mv.eqs.len() != 2 || mv.neqs.len() != 1 {
        return false;
    }
    let Some((mid_v, mid_repl)) = extract_linear_def(&mv.eqs[0], &[]) else {
        return false;
    };
    let Some((u, v, rem_lin)) = factor_prog_quadratic(&mv.eqs[1], &mv.neqs[0], &mid_v, &mid_repl)
    else {
        return false;
    };
    let Some(v_repl) = solve_affine_for(&rem_lin, &v) else {
        return false;
    };
    let obj_2 = domain_check::substitute_expr(
        &domain_check::substitute_expr(&mv.obj, &mid_v, &mid_repl),
        &v,
        &v_repl,
    );
    let Some(w_pt) = env.get(&u) else {
        return false;
    };
    let opt = UnivarOpt {
        kind: mv.kind,
        var: u,
        domain: OptDomain::Interval(OptBounds::default()),
        obj: obj_2,
    };
    super::verify_univar_any(&opt, val, w_pt, None)
}

fn factor_prog_quadratic(
    quad_eq: &Expr,
    neq_guard: &Expr,
    mid_v: &SymbolId,
    mid_repl: &Expr,
) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, ql, qr) = domain_check::substitute_expr(quad_eq, mid_v, mid_repl)
    else {
        return None;
    };
    let q_res = Expr::add(vec![
        ql.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), qr.as_ref().clone()]),
    ]);
    let syms: Vec<SymbolId> = q_res.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return None;
    }
    let (u, v) = (syms[0].clone(), syms[1].clone());
    let qp = MultiPoly::from_expr(&q_res).ok()??;
    let factor = MultiPoly::var(u.clone())
        .checked_sub(&MultiPoly::var(v.clone()))
        .ok()?;
    let rem_lin = qp.exact_div(&factor).ok()??;
    let Expr::Rel(RelOp::Neq, nl, nr) = neq_guard else {
        return None;
    };
    if **nr != Expr::int(0) {
        return None;
    }
    let n_sub = domain_check::substitute_expr(nl, mid_v, mid_repl);
    let np = MultiPoly::from_expr(&n_sub).ok()??;
    np.exact_div(&factor)
        .ok()
        .flatten()
        .map(|_| (u, v, rem_lin.to_expr()))
}
