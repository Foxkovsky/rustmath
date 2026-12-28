//! Triangular substitution, derivative evaluation and progression ratios.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};

use crate::poly::multivar::MultiPoly;

use crate::verify::domain_check_substitute;

use super::super::deriv_rules::differentiate;
use super::super::eval_point::substitute_many;
use super::helpers::eval_clean;
use super::parse::{MultivarOpt, OptBounds, OptDomain, UnivarOpt};
use super::parse_mv::encode_mv_result;
use super::univar::solve_univar;

/// Solves elimination-reduced multivariable optimization problems.
pub(super) fn solve_multivar_elim(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    let expanded = expand_eval_where_derivs(mv);
    solve_direct_subst(&expanded).or_else(|| solve_arith_geom_elim(&expanded))
}

fn expand_eval_where_derivs(mv: &MultivarOpt) -> MultivarOpt {
    MultivarOpt {
        kind: mv.kind,
        vars: mv.vars.clone(),
        eqs: mv.eqs.iter().map(expand_derivs_in).collect(),
        ineqs: mv.ineqs.iter().map(expand_derivs_in).collect(),
        neqs: mv.neqs.iter().map(expand_derivs_in).collect(),
        obj: expand_derivs_in(&mv.obj),
    }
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
        && let Ok((df, _)) = differentiate(body, v)
    {
        return domain_check_substitute(&df, v, r);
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

fn solve_direct_subst(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    let mut eqs: Vec<Expr> = mv
        .eqs
        .iter()
        .filter(|e| !is_tuple_assign(e))
        .cloned()
        .collect();
    if eqs.is_empty() {
        return None;
    }
    let (mut obj, mut ineqs, mut chain) = (mv.obj.clone(), mv.ineqs.clone(), Vec::new());
    for _ in 0..8 {
        let Some((idx, sym, repl)) = (0..eqs.len())
            .find_map(|i| extract_linear_def(&eqs[i], &mv.vars).map(|(s, r)| (i, s, r)))
        else {
            break;
        };
        eqs.remove(idx);
        chain.push((sym.clone(), repl.clone()));
        obj = domain_check_substitute(&obj, &sym, &repl);
        eqs = eqs
            .into_iter()
            .map(|e| domain_check_substitute(&e, &sym, &repl))
            .collect();
        ineqs = ineqs
            .into_iter()
            .map(|e| domain_check_substitute(&e, &sym, &repl))
            .collect();
    }
    if !eqs.is_empty() || obj.free_symbols().len() != 1 {
        return None;
    }
    let var = obj.free_symbols().into_iter().next()?;
    let bounds = collect_1d_bounds(&ineqs, &var)?;
    let solved = solve_univar(&UnivarOpt {
        kind: mv.kind,
        var: var.clone(),
        domain: OptDomain::Interval(bounds),
        obj,
    })?;
    let mut env = BTreeMap::new();
    env.insert(var, solved.pts.first()?.clone());
    for (sym, repl) in chain.into_iter().rev() {
        let v = eval_clean(&substitute_many(&repl, &env));
        env.insert(sym, v);
    }
    encode_mv_result(mv, solved.val, &env, Vec::new())
}

fn is_tuple_assign(rel: &Expr) -> bool {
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

fn solve_affine_for(res: &Expr, sym: &SymbolId) -> Option<Expr> {
    let p = MultiPoly::from_expr(res).ok()??;
    if p.degree_in(sym) != 1 {
        return None;
    }
    let coeffs = p.coeffs_in(sym);
    let pivot = coeffs.get(&1)?.as_constant()?.checked_recip().ok()?;
    let b = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    Some(b.checked_scale(&pivot.neg_val()).ok()?.to_expr())
}

fn solve_arith_geom_elim(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if mv.vars.len() != 3 || mv.eqs.len() != 2 || mv.neqs.len() != 1 {
        return None;
    }
    let (mid_v, mid_repl) = extract_linear_def(&mv.eqs[0], &[])?;
    let Expr::Rel(RelOp::Eq, ql, qr) = domain_check_substitute(&mv.eqs[1], &mid_v, &mid_repl)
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
    let (u, v) = (&syms[0], &syms[1]);
    let qp = MultiPoly::from_expr(&q_res).ok()??;
    let factor = MultiPoly::var(u.clone())
        .checked_sub(&MultiPoly::var(v.clone()))
        .ok()?;
    let rem_lin = qp.exact_div(&factor).ok()??;
    let v_repl = solve_affine_for(&rem_lin.to_expr(), v)?;
    let obj_2 = domain_check_substitute(
        &domain_check_substitute(&mv.obj, &mid_v, &mid_repl),
        v,
        &v_repl,
    );
    let solved = solve_univar(&UnivarOpt {
        kind: mv.kind,
        var: u.clone(),
        domain: OptDomain::Interval(OptBounds::default()),
        obj: obj_2,
    })?;
    let mut env = BTreeMap::new();
    env.insert(u.clone(), solved.pts.first()?.clone());
    env.insert(v.clone(), eval_clean(&substitute_many(&v_repl, &env)));
    env.insert(mid_v, eval_clean(&substitute_many(&mid_repl, &env)));
    encode_mv_result(mv, solved.val, &env, Vec::new())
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
