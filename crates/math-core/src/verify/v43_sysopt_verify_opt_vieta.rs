//! Independent TCB verifier for univariate polynomial closed-interval opt.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, Interval, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::common::{v_cmp, v_const_eq, v_quad_roots_rat, v_sub_one};
use super::opt_v::VOptKind;

pub(super) fn verify_quad_poly_opt(
    poly: &UniPoly,
    var: &SymbolId,
    iv: &Interval,
    kind: VOptKind,
    claimed: &Expr,
) -> bool {
    let Some(cands) = quad_poly_crit_cands_v(poly, iv) else {
        return false;
    };
    let pe = poly.to_expr(var);
    let (mut best_v, mut best_pts): (Option<Expr>, Vec<Expr>) = (None, Vec::new());
    for pt in cands {
        let v = v_sub_one(&pe, var, &pt);
        match &best_v {
            None => {
                best_v = Some(v);
                best_pts = vec![pt];
            }
            Some(bv) => {
                let Some(ord) = v_cmp(&v, bv) else {
                    return false;
                };
                if (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater)
                {
                    best_v = Some(v);
                    best_pts = vec![pt];
                } else if ord == Ordering::Equal && !best_pts.iter().any(|p| v_const_eq(p, &pt)) {
                    best_pts.push(pt);
                }
            }
        }
    }
    let Some(bv) = best_v else {
        return false;
    };
    match_opt_best_v(kind, &bv, &best_pts, claimed)
}

fn quad_poly_crit_cands_v(poly: &UniPoly, iv: &Interval) -> Option<Vec<Expr>> {
    if poly.degree().is_some_and(|d| d > 3) {
        return None;
    }
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        return None;
    };
    let mut cands = vec![lo.clone(), hi.clone()];
    if let Ok(dp) = poly.derivative()
        && !dp.is_zero()
        && dp.degree().is_some_and(|d| d <= 2)
    {
        let a = if dp.degree() == Some(2) {
            dp.coeff(2)
        } else {
            Rat::zero()
        };
        if let Some(rts) = v_quad_roots_rat(&a, &dp.coeff(1), &dp.coeff(0)) {
            for r in rts {
                if v_cmp(&r, lo).is_some_and(|o| o != Ordering::Less)
                    && v_cmp(&r, hi).is_some_and(|o| o != Ordering::Greater)
                {
                    cands.push(r);
                }
            }
        }
    }
    Some(cands)
}

fn match_opt_best_v(kind: VOptKind, bv: &Expr, best_pts: &[Expr], claimed: &Expr) -> bool {
    if !kind.is_arg() {
        return v_const_eq(claimed, bv);
    }
    if best_pts.len() == 1 {
        return v_const_eq(claimed, &best_pts[0]);
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = claimed
    else {
        return false;
    };
    name.as_str() == "set_list"
        && args.len() == best_pts.len()
        && best_pts
            .iter()
            .all(|p| args.iter().any(|a| v_const_eq(a, p)))
}
