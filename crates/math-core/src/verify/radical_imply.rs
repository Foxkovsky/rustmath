//! Independent TCB algebraic implication checks for extended radical equations:
//! general two-sqrt, product-sqrt, and cube-root reductions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::num::Rat;

use super::filter_cert::matches_expected;
use super::numeric_eval::rat_expr;
use super::solution::difference_expr;
use super::{exact_eval, interval_scan};

/// Returns true when `target = 0` is an algebraically certified consequence of `l1 = r1`.
pub(super) fn check(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    check_two_sqrt_any(l1, r1, target)
        || check_product_sqrt(l1, r1, target)
        || check_two_cbrt(l1, r1, target)
        || super::radical_imply_ext::check(l1, r1, target)
}

fn check_two_sqrt_any(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    split_two_sqrts(l1, r1).is_some_and(|(a, b, c)| {
        matches_expected(target, &interval_scan::sqrt_sum_square(&a, &b, &c))
    })
}

pub(super) fn split_two_sqrts(l1: &Expr, r1: &Expr) -> Option<(Expr, Expr, Expr)> {
    let (mut sqrts, mut rest) = (Vec::new(), Vec::new());
    for signed in collect_diff_terms(l1, r1) {
        if let Some((c, rad)) = scaled_sqrt_rat(&signed) {
            let sq = c.checked_mul(&c).ok()?;
            let eff = if sq.is_one() {
                rad
            } else {
                Expr::mul(vec![rat_expr(&sq), rad])
            };
            sqrts.push(eff);
        } else if contains_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    if sqrts.len() != 2 {
        return None;
    }
    let (a, b) = (sqrts.remove(0), sqrts.remove(0));
    Some((a, b, Expr::mul(vec![Expr::int(-1), sum_expr(rest)])))
}

fn check_product_sqrt(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    product_sqrt_poly(l1, r1).is_some_and(|expected| matches_expected(target, &expected))
}

pub(super) fn product_sqrt_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (mut prod, mut rest) = (None, Vec::new());
    for signed in collect_diff_terms(l1, r1) {
        if let Some((f, r)) = split_prod_sqrt(&signed) {
            if prod.is_some() {
                return None;
            }
            prod = Some((f, r));
        } else if contains_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    let (factor, rad) = prod?;
    let rhs = Expr::mul(vec![Expr::int(-1), sum_expr(rest)]);
    Some(difference_expr(
        &Expr::mul(vec![Expr::pow(factor, Expr::int(2)), rad]),
        &Expr::pow(rhs, Expr::int(2)),
    ))
}

fn split_prod_sqrt(expr: &Expr) -> Option<(Expr, Expr)> {
    let mut items = Vec::new();
    flatten_mul(expr, &mut items);
    let (mut rad, mut rest) = (None, Vec::new());
    for item in items {
        if let Expr::Func(FuncKind::Sqrt, args) = item
            && args.len() == 1
            && !args[0].free_symbols().is_empty()
        {
            if rad.is_some() {
                return None;
            }
            rad = Some(args[0].clone());
        } else if contains_radical(item) {
            return None;
        } else {
            rest.push(item.clone());
        }
    }
    Some((mul_expr(rest), rad?))
}

fn check_two_cbrt(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    two_cbrt_poly(l1, r1).is_some_and(|expected| matches_expected(target, &expected))
}

pub(super) fn two_cbrt_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (mut cbrts, mut rest) = (Vec::new(), Vec::new());
    for signed in collect_diff_terms(l1, r1) {
        if let Some((c, 3, rad)) = scaled_root_rat(&signed)
            && (c.is_one() || c.neg_val().is_one())
        {
            cbrts.push((c.is_negative(), rad));
        } else if contains_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    if cbrts.len() != 2 {
        return None;
    }
    let ((n1, r1_rad), (n2, r2_rad)) = (cbrts.remove(0), cbrts.remove(0));
    let mut c = Expr::mul(vec![Expr::int(-1), sum_expr(rest)]);
    let s = if n1 {
        c = Expr::mul(vec![Expr::int(-1), c]);
        if n2 { 1 } else { -1 }
    } else if n2 {
        -1
    } else {
        1
    };
    let c3 = Expr::pow(c, Expr::int(3));
    let inner = Expr::add(vec![
        c3.clone(),
        Expr::mul(vec![Expr::int(-1), r1_rad.clone()]),
        Expr::mul(vec![Expr::int(-s), r2_rad.clone()]),
    ]);
    Some(difference_expr(
        &Expr::pow(inner, Expr::int(3)),
        &Expr::mul(vec![Expr::int(27 * s), c3, r1_rad, r2_rad]),
    ))
}

pub(super) fn scaled_sqrt_rat(expr: &Expr) -> Option<(Rat, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut rad) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if rad.is_none()
            && let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
        {
            rad = Some(args[0].clone());
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, rad?))
}

pub(super) fn scaled_root_rat(expr: &Expr) -> Option<(Rat, i64, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if found.is_none()
            && let Expr::Func(FuncKind::Root, args) = f
            && args.len() == 2
            && let Expr::Int(v) = &args[0]
            && let Some(d) = v.to_i64().filter(|d| (3..=32).contains(d))
        {
            found = Some((d, args[1].clone()));
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

pub(super) fn contains_radical(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, _) => true,
        Expr::Pow(_, e) => exact_eval::constant_rational(e)
            .is_some_and(|r| r.denom().to_i64().is_some_and(|d| d >= 2)),
        other => other.any_child(contains_radical),
    }
}

pub(super) fn collect_diff_terms(left: &Expr, right: &Expr) -> Vec<Expr> {
    let mut raw = Vec::new();
    flatten_signed(left, 1, &mut raw);
    flatten_signed(right, -1, &mut raw);
    raw.into_iter()
        .filter(|(_, t)| !matches!(t, Expr::Int(v) if v.is_zero()))
        .map(|(s, t)| {
            if s < 0 {
                Expr::mul(vec![Expr::int(-1), t.clone()])
            } else {
                t.clone()
            }
        })
        .collect()
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_signed(x, sign, out)),
        other => out.push((sign, other)),
    }
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

pub(super) fn sum_expr(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}

fn mul_expr(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}
