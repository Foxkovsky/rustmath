//! Independent verification utilities for `v43_param_ext_verify`: exact arithmetic,
//! root certification, Sturm root-set equality, and rational cell probing.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::sturm::{real_root_count, square_free_part};
pub(super) use crate::canon::interval::samples::{
    between as v_between_rat, open_cells as v_rat_cell_samples,
};
pub(super) use crate::verify::interval_roots::{
    certified_cuts as v_certified_roots, exact_poly_sqrt as v_exact_poly_sqrt,
    known_cuts as v_extract_known_roots,
};

/// Decoded 1D parameter region from `Domain::constraints`.
#[derive(Clone, Debug)]
pub(super) struct VParamConstraints {
    pub(super) poly_guards: Vec<(RelOp, UniPoly)>,
    pub(super) eq_pt: Option<Rat>,
}

pub(super) fn v_rat_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn v_as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) => Some(Rat::from_int(n.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(xs) if !xs.is_empty() => {
            let mut acc = Rat::one();
            for x in xs {
                acc = acc.checked_mul(&v_as_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let k = v_as_i64(e)?;
            v_as_rat(b)?.checked_pow(i32::try_from(k).ok()?).ok()
        }
        Expr::Add(xs) if !xs.is_empty() => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&v_as_rat(x)?).ok()?;
            }
            Some(acc)
        }
        _ => None,
    }
}

pub(super) fn v_as_i64(expr: &Expr) -> Option<i64> {
    let r = v_as_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64()).flatten()
}

pub(super) fn v_diff_expr(lhs: &Expr, rhs: &Expr) -> Expr {
    Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ])
}

pub(super) fn v_flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn v_rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

pub(super) use crate::ast::binders::call_args as v_func_args;

pub(super) fn v_collect_syms(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    match expr {
        Expr::Symbol(s) => {
            out.insert(s.clone());
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) | Expr::Func(_, xs) => {
            for x in xs {
                v_collect_syms(x, out);
            }
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            v_collect_syms(a, out);
            v_collect_syms(b, out);
        }
        Expr::FuncCall { args, .. } => {
            for a in args {
                v_collect_syms(a, out);
            }
        }
        _ => {}
    }
}

pub(super) fn v_subst(expr: &Expr, var: &SymbolId, val: &Expr) -> Expr {
    v_subst_depth(expr, var, val, 0)
}

fn v_subst_depth(expr: &Expr, var: &SymbolId, val: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    let sub_vec = |xs: &[Expr]| {
        xs.iter()
            .map(|x| v_subst_depth(x, var, val, next))
            .collect()
    };
    match expr {
        Expr::Symbol(s) if s == var => val.clone(),
        Expr::Add(xs) => Expr::add(sub_vec(xs)),
        Expr::Mul(xs) => Expr::mul(sub_vec(xs)),
        Expr::Pow(b, e) => Expr::pow(
            v_subst_depth(b, var, val, next),
            v_subst_depth(e, var, val, next),
        ),
        Expr::Func(k, xs) => Expr::func(*k, sub_vec(xs)),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            v_subst_depth(l, var, val, next),
            v_subst_depth(r, var, val, next),
        ),
        Expr::System(xs) => Expr::system(sub_vec(xs)),
        Expr::FuncCall { name, order, args } => {
            Expr::func_call(name.clone(), *order, sub_vec(args))
        }
        _ => expr.clone(),
    }
}

pub(super) fn v_mp_to_uni(mp: &MultiPoly, var: &SymbolId) -> Option<UniPoly> {
    if mp.is_zero() {
        return Some(UniPoly::zero());
    }
    UniPoly::from_expr(&mp.to_expr(), var).ok()?
}

pub(super) fn v_polys_same_real_roots(p: &UniPoly, q: &UniPoly) -> Option<bool> {
    if p.is_zero() || q.is_zero() {
        return Some(p.is_zero() && q.is_zero());
    }
    let rp = square_free_part(p).ok()?;
    let rq = square_free_part(q).ok()?;
    let g = rp.checked_gcd(&rq).ok()?;
    let dp = rp.checked_div_rem(&g).ok()?.0;
    let dq = rq.checked_div_rem(&g).ok()?.0;
    Some(real_root_count(&dp).ok()? == 0 && real_root_count(&dq).ok()? == 0)
}
