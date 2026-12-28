//! Independent TCB algebraic implication checks for cube-root radical shapes:
//! sqrt-vs-cbrt, three cube roots, and monomial cube roots.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::num::Int;

use super::filter_cert::matches_expected;
use super::numeric_eval::rat_expr;
use super::radical_imply::{
    collect_diff_terms, contains_radical, flatten_mul, scaled_root_rat, scaled_sqrt_rat,
};
use super::solution::difference_expr;

/// Returns true when `target = 0` is an algebraically certified consequence of `l1 = r1`.
pub(super) fn check(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    consequence_poly(l1, r1).is_some_and(|expected| matches_expected(target, &expected))
}

/// Returns an independent algebraic consequence `P(x)` such that `l1 = r1 => P(x) = 0`.
pub(super) fn consequence_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    sqrt_eq_cbrt_poly(l1, r1)
        .or_else(|| three_cbrt_poly(l1, r1))
        .or_else(|| monomial_cbrt_poly(l1, r1))
}

pub(super) fn split_sqrt_eq_cbrt(l1: &Expr, r1: &Expr) -> Option<(Expr, Expr, bool)> {
    let terms = collect_diff_terms(l1, r1);
    if terms.len() != 2 {
        return None;
    }
    let (mut sq, mut cb) = (None, None);
    for t in terms {
        if let Some((c, r)) = scaled_sqrt_rat(&t) {
            if sq.is_some() {
                return None;
            }
            sq = Some((c, r));
        } else if let Some((c, 3, r)) = scaled_root_rat(&t) {
            if cb.is_some() {
                return None;
            }
            cb = Some((c, r));
        } else {
            return None;
        }
    }
    let ((c1, r1), (c2, r2)) = (sq?, cb?);
    let c1_sq = c1.checked_mul(&c1).ok()?;
    let c2_abs = if c2.is_negative() {
        c2.neg_val()
    } else {
        c2.clone()
    };
    let c2_cube = c2_abs.checked_pow(3).ok()?;
    let a = if c1_sq.is_one() {
        r1
    } else {
        Expr::mul(vec![rat_expr(&c1_sq), r1])
    };
    let b = if c2_cube.is_one() {
        r2
    } else {
        Expr::mul(vec![rat_expr(&c2_cube), r2])
    };
    Some((a, b, c1.is_negative() != c2.is_negative()))
}

fn sqrt_eq_cbrt_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (a, b, _) = split_sqrt_eq_cbrt(l1, r1)?;
    Some(difference_expr(
        &Expr::pow(a, Expr::int(3)),
        &Expr::pow(b, Expr::int(2)),
    ))
}

pub(super) fn split_three_cbrts(l1: &Expr, r1: &Expr) -> Option<(Expr, Expr, Expr)> {
    let mut terms = Vec::new();
    for signed in collect_diff_terms(l1, r1) {
        let (c, 3, rad) = scaled_root_rat(&signed)? else {
            return None;
        };
        let c3 = c.checked_pow(3).ok()?;
        let eff = if c3.is_one() {
            rad
        } else {
            Expr::mul(vec![rat_expr(&c3), rad])
        };
        terms.push(eff);
    }
    if terms.len() != 3 {
        return None;
    }
    Some((terms.remove(0), terms.remove(0), terms.remove(0)))
}

fn three_cbrt_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (u, v, w) = split_three_cbrts(l1, r1)?;
    let sum = Expr::add(vec![u.clone(), v.clone(), w.clone()]);
    Some(difference_expr(
        &Expr::pow(sum, Expr::int(3)),
        &Expr::mul(vec![Expr::int(27), u, v, w]),
    ))
}

pub(super) fn split_monomial_cbrt(l1: &Expr, r1: &Expr) -> Option<(Expr, Expr)> {
    let (lc, lh) = cube_monomial(l1)?;
    let (rc, rh) = cube_monomial(r1)?;
    (lh || rh).then_some((lc, rc))
}

fn monomial_cbrt_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (lc, rc) = split_monomial_cbrt(l1, r1)?;
    Some(difference_expr(&lc, &rc))
}

fn cube_monomial(expr: &Expr) -> Option<(Expr, bool)> {
    let mut items = Vec::new();
    flatten_mul(expr, &mut items);
    let (mut out, mut has_cbrt) = (Vec::new(), false);
    for f in items {
        if let Expr::Func(FuncKind::Root, args) = f
            && args.len() == 2
            && matches!(&args[0], Expr::Int(v) if *v == Int::from_i64(3))
        {
            has_cbrt = true;
            out.push(args[1].clone());
        } else if contains_radical(f) {
            return None;
        } else {
            out.push(Expr::pow(f.clone(), Expr::int(3)));
        }
    }
    let prod = match out.len() {
        0 => Expr::int(1),
        1 => out.remove(0),
        _ => Expr::mul(out),
    };
    Some((prod, has_cbrt))
}
