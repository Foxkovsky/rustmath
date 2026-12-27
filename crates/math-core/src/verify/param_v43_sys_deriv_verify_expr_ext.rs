//! Independent TCB verifier for extended `Answer::Expr` results:
//! Chebyshev minimax `opt_argmin`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots};
use super::expr::pick_opt_surd;
use super::num::{certified_tcb_roots, v_const_rat, v_int_to_rat, v_rat_to_expr};
use super::opt::v_compact_endpoints;
use super::parse::{v_func_args, v_parse_binder};
use super::subst::{v_replace_exact, v_subst};

pub(super) fn verify_chebyshev_opt(problem: &Expr, claimed: &Expr) -> bool {
    let Some(got) = exact_eval::constant_expr_value(claimed) else {
        return false;
    };
    let Some([ab, inner]) = v_func_args(problem, "opt_argmin", 2) else {
        return false;
    };
    let Some((a_sym, _)) = v_parse_binder(ab, None) else {
        return false;
    };
    let Some([xb, abs_e]) = v_func_args(inner, "opt_max", 2) else {
        return false;
    };
    let Some((x_sym, x_dom)) = v_parse_binder(xb, None) else {
        return false;
    };
    let Some((lo, hi)) = v_compact_endpoints(&x_dom) else {
        return false;
    };
    let Some((g_e, c_a)) = v_chebyshev_linear_split(abs_e, &a_sym) else {
        return false;
    };
    let Some((mn, mx)) = v_g_minmax(&g_e, &x_sym, &lo, &hi) else {
        return false;
    };
    let Ok(avg) = mn
        .checked_add(&mx)
        .and_then(|s| s.checked_div(&QuadSurd::from_rat(&Rat::from_i64(2))))
    else {
        return false;
    };
    let Ok(exp) = QuadSurd::from_rat(&Rat::zero())
        .checked_sub(&avg)
        .and_then(|n| n.checked_div(&QuadSurd::from_rat(&c_a)))
    else {
        return false;
    };
    interval_roots::compare_surds(&got, &exp) == Some(Ordering::Equal)
}

fn v_chebyshev_linear_split(abs_e: &Expr, a_sym: &SymbolId) -> Option<(Expr, Rat)> {
    let Expr::Func(FuncKind::Abs, args) = abs_e else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let g_e = v_subst(&args[0], a_sym, &Expr::int(0));
    let c_a = v_const_rat(&Expr::add(vec![
        v_subst(&args[0], a_sym, &Expr::int(1)),
        Expr::mul(vec![Expr::int(-1), g_e.clone()]),
    ]))?;
    if c_a.is_zero() {
        return None;
    }
    let two_ca = c_a.checked_mul(&Rat::from_i64(2)).ok()?;
    let at2 = v_subst(&args[0], a_sym, &Expr::int(2));
    let lin2 = Expr::add(vec![g_e.clone(), v_rat_to_expr(&two_ca)]);
    super::super::eval::eval_diff_is_zero(&at2, &lin2).then_some((g_e, c_a))
}

fn v_g_minmax(g: &Expr, x: &SymbolId, lo: &Rat, hi: &Rat) -> Option<(QuadSurd, QuadSurd)> {
    let (poly, a, b) = if let Ok(Some(u)) = UniPoly::from_expr(g, x) {
        (u, lo.clone(), hi.clone())
    } else {
        let u_s = SymbolId::new("__vu3");
        let cb = Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::Symbol(x.clone())]);
        let sub = v_subst(
            &v_replace_exact(g, &cb, &Expr::Symbol(u_s.clone())),
            x,
            &Expr::pow(Expr::Symbol(u_s.clone()), Expr::int(3)),
        );
        let cbrt = |r: &Rat| {
            r.is_integer()
                .then(|| r.numer().to_i64())
                .flatten()
                .and_then(|n| (-20..=20i64).find(|&k| k * k * k == n))
                .map(v_int_to_rat)
        };
        (UniPoly::from_expr(&sub, &u_s).ok()??, cbrt(lo)?, cbrt(hi)?)
    };
    let (ls, hs) = (QuadSurd::from_rat(&a), QuadSurd::from_rat(&b));
    let mut pts = vec![ls.clone(), hs.clone()];
    for rt in certified_tcb_roots(&poly.derivative().ok()?)? {
        if interval_roots::compare_surds(&rt, &ls)? != Ordering::Less
            && interval_roots::compare_surds(&rt, &hs)? != Ordering::Greater
        {
            pts.push(rt);
        }
    }
    let vals: Vec<_> = pts
        .iter()
        .map(|p| poly.eval_surd(p).ok())
        .collect::<Option<Vec<_>>>()?;
    Some((pick_opt_surd(&vals, true)?, pick_opt_surd(&vals, false)?))
}
