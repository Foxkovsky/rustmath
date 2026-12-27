//! Univariate polynomial closed-interval opt.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, Interval, SymbolId};
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::{clean, exact_cmp, exact_eq, sub_one};
use super::opt::OptKind;

pub(super) fn opt_unipoly_on_closed(
    poly: &UniPoly,
    iv: &Interval,
    kind: OptKind,
) -> Option<(Expr, Expr)> {
    let cands = collect_poly_crit_cands(poly, iv)?;
    let var = SymbolId::new("__t");
    let p_expr = poly.to_expr(&var);
    let (mut best_v, mut best_pts): (Option<Expr>, Vec<Expr>) = (None, Vec::new());
    for pt in cands {
        let v = clean(&sub_one(&p_expr, &var, &pt));
        match &best_v {
            None => {
                best_v = Some(v);
                best_pts = vec![pt];
            }
            Some(bv) => {
                let ord = exact_cmp(&v, bv)?;
                let better = (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater);
                if better {
                    best_v = Some(v);
                    best_pts = vec![pt];
                } else if ord == Ordering::Equal && !best_pts.iter().any(|p| exact_eq(p, &pt)) {
                    best_pts.push(pt);
                }
            }
        }
    }
    let bv = best_v?;
    if kind.is_arg() {
        let claimed = if best_pts.len() == 1 {
            best_pts[0].clone()
        } else {
            Expr::func_call(SymbolId::new("set_list"), 0, best_pts)
        };
        Some((claimed, bv))
    } else {
        Some((bv, best_pts.into_iter().next()?))
    }
}

fn collect_poly_crit_cands(poly: &UniPoly, iv: &Interval) -> Option<Vec<Expr>> {
    let (Endpoint::Finite(lo), Endpoint::Finite(hi)) =
        (iv.lower().endpoint(), iv.upper().endpoint())
    else {
        return None;
    };
    if !iv.lower().is_inclusive() || !iv.upper().is_inclusive() {
        return None;
    }
    let mut cands = vec![lo.clone(), hi.clone()];
    let dp = poly.derivative().ok()?;
    if !dp.is_zero() {
        let ext = real_roots(&dp).ok()?;
        if ext.unresolved_real {
            return None;
        }
        for (rt, _) in ext.roots {
            if exact_cmp(&rt, lo)? != Ordering::Less && exact_cmp(&rt, hi)? != Ordering::Greater {
                cands.push(rt);
            }
        }
    }
    Some(cands)
}
