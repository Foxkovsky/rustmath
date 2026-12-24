//! Independent TCB algebraic implication checks for extended radical equations:
//! general two-sqrt, product-sqrt, quartic-quadratic, two cube roots,
//! fractional powers, and single-abs radical equations.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::num::Rat;

use super::filter_cert::matches_expected;
use super::numeric_eval::rat_expr;
use super::solution::difference_expr;
use super::{eval, exact_eval, interval_scan};

/// Returns true when `target = 0` is an algebraically certified consequence of `l1 = r1`.
pub(super) fn check(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    if has_abs(l1) || has_abs(r1) {
        return check_single_abs(l1, r1, target);
    }
    check_two_sqrt_any(l1, r1, target)
        || check_product_sqrt(l1, r1, target)
        || check_quartic_quad(l1, r1, target)
        || check_two_cbrt(l1, r1, target)
        || check_frac_pow(l1, r1, target)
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

fn check_quartic_quad(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    quartic_quad_poly(l1, r1).is_some_and(|expected| matches_expected(target, &expected))
}

pub(super) fn quartic_quad_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (mut sq, mut qr, mut rest) = (None, None, Vec::new());
    for signed in collect_diff_terms(l1, r1) {
        if let Some((c, rad)) = scaled_sqrt_rat(&signed) {
            if sq.is_some() {
                return None;
            }
            sq = Some((c, rad));
        } else if let Some((c, deg, rad)) = scaled_root_rat(&signed) {
            if qr.is_some() || deg % 4 != 0 {
                return None;
            }
            qr = Some((c, deg, rad));
        } else if contains_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    let ((a, u), (b, deg, q_rad)) = (sq?, qr?);
    let k = deg / 4;
    if !(1..=8).contains(&k)
        || !eval::eval_diff_is_zero(&Expr::pow(u.clone(), Expr::int(k)), &q_rad)
    {
        return None;
    }
    let a2 = a.checked_mul(&a).ok()?;
    let b2 = b.checked_mul(&b).ok()?;
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let c = sum_expr(rest);
    let lhs = Expr::pow(
        Expr::add(vec![
            Expr::mul(vec![rat_expr(&a2), u.clone()]),
            Expr::pow(c.clone(), Expr::int(2)),
        ]),
        Expr::int(2),
    );
    let coef = Expr::add(vec![
        rat_expr(&b2),
        Expr::mul(vec![rat_expr(&two_a.neg_val()), c]),
    ]);
    Some(difference_expr(
        &lhs,
        &Expr::mul(vec![Expr::pow(coef, Expr::int(2)), u]),
    ))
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

fn check_frac_pow(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    let Some((base, p, q, rhs)) = split_frac_pow(l1, r1) else {
        return false;
    };
    let full = difference_expr(
        &Expr::pow(base.clone(), Expr::int(p)),
        &Expr::pow(rhs.clone(), Expr::int(q)),
    );
    if matches_expected(target, &full) {
        return true;
    }
    exact_const_root(&rhs, q, p).is_some_and(|m| {
        let reduced = if p % 2 != 0 {
            difference_expr(&base, &rat_expr(&m))
        } else if let Ok(m2) = m.checked_mul(&m) {
            difference_expr(&Expr::pow(base, Expr::int(2)), &rat_expr(&m2))
        } else {
            return false;
        };
        matches_expected(target, &reduced)
    })
}

pub(super) fn split_frac_pow(l1: &Expr, r1: &Expr) -> Option<(Expr, i64, i64, Expr)> {
    let (mut found, mut rest) = (None, Vec::new());
    for signed in collect_diff_terms(l1, r1) {
        if let Some(fp) = scaled_frac_pow_rat(&signed) {
            if found.is_some() {
                return None;
            }
            found = Some(fp);
        } else if contains_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    let (c, base, p, q) = found?;
    let inv_c = Rat::one().checked_div(&c).ok()?;
    Some((
        base,
        p,
        q,
        Expr::mul(vec![rat_expr(&inv_c.neg_val()), sum_expr(rest)]),
    ))
}

fn check_single_abs(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    let mut inners = Vec::new();
    collect_abs(l1, &mut inners);
    collect_abs(r1, &mut inners);
    let Some(first) = inners.first() else {
        return false;
    };
    if inners.iter().any(|e| !eval::eval_diff_is_zero(e, first)) {
        return false;
    }
    let (lp, rp) = (replace_abs(l1, false), replace_abs(r1, false));
    let (ln, rn) = (replace_abs(l1, true), replace_abs(r1, true));
    let (Some(pp), Some(np)) = (branch_poly(&lp, &rp), branch_poly(&ln, &rn)) else {
        return false;
    };
    if (eval::eval_diff_is_zero(&pp, &np)
        || super::rational_eval::numerators_equal((&pp, &Expr::int(0)), (&np, &Expr::int(0))))
        && matches_expected(target, &pp)
    {
        return true;
    }
    matches_expected(target, &Expr::mul(vec![pp, np]))
}

pub(super) fn branch_poly(l: &Expr, r: &Expr) -> Option<Expr> {
    if let Some((rad, rhs)) = interval_scan::isolated_single_sqrt(l, r)
        .or_else(|| interval_scan::isolated_single_sqrt(r, l))
    {
        return Some(difference_expr(&rad, &Expr::pow(rhs, Expr::int(2))));
    }
    if let (Expr::Func(FuncKind::Sqrt, a), Expr::Func(FuncKind::Sqrt, b)) = (l, r)
        && a.len() == 1
        && b.len() == 1
    {
        return Some(difference_expr(&a[0], &b[0]));
    }
    if let Some((a, b, c)) = split_two_sqrts(l, r) {
        return Some(interval_scan::sqrt_sum_square(&a, &b, &c));
    }
    if let Some(p) = product_sqrt_poly(l, r) {
        return Some(p);
    }
    if let Some((base, p, q, rhs)) = split_frac_pow(l, r) {
        if let Some(m) = exact_const_root(&rhs, q, p) {
            return Some(if p % 2 != 0 {
                difference_expr(&base, &rat_expr(&m))
            } else {
                difference_expr(
                    &Expr::pow(base, Expr::int(2)),
                    &rat_expr(&m.checked_mul(&m).ok()?),
                )
            });
        }
        return Some(difference_expr(
            &Expr::pow(base, Expr::int(p)),
            &Expr::pow(rhs, Expr::int(q)),
        ));
    }
    super::radical_imply_ext::consequence_poly(l, r)
}

fn exact_const_root(rhs: &Expr, q: i64, p: i64) -> Option<Rat> {
    let val = exact_eval::constant_rational(rhs)?;
    if val.is_negative() || p <= 0 || q <= 0 {
        return None;
    }
    let pow_q = val.checked_pow(i32::try_from(q).ok()?).ok()?;
    let m = u32::try_from(p).ok()?;
    let nr = exact_root_i64(pow_q.numer().to_i64()?, m)?;
    let dr = exact_root_i64(pow_q.denom().to_i64()?, m)?;
    Rat::from_i64(nr).checked_div(&Rat::from_i64(dr)).ok()
}

fn exact_root_i64(v: i64, m: u32) -> Option<i64> {
    if v < 0 {
        return None;
    }
    if v <= 1 {
        return Some(v);
    }
    let est = (v as f64).powf(1.0 / f64::from(m)).round() as i64;
    ((est.saturating_sub(2).max(1))..=(est.saturating_add(2)))
        .find(|&cand| cand.checked_pow(m) == Some(v))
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
            && let Some((d, rad)) = super::radical_nested_verify::root_atom(f)
        {
            found = Some((d, rad));
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

fn scaled_frac_pow_rat(expr: &Expr) -> Option<(Rat, Expr, i64, i64)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if found.is_none()
            && let Expr::Pow(b, e) = f
            && let Some(r) = exact_eval::constant_rational(e)
            && let (Some(p), Some(q)) = (r.numer().to_i64(), r.denom().to_i64())
            && (1..=6).contains(&p)
            && (2..=6).contains(&q)
            && !b.free_symbols().is_empty()
        {
            found = Some((b.as_ref().clone(), p, q));
        } else {
            return None;
        }
    }
    let (base, p, q) = found?;
    (!coeff.is_zero()).then_some((coeff, base, p, q))
}

pub(super) fn has_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(has_abs)
}

pub(super) fn contains_radical(expr: &Expr) -> bool {
    contains_radical_depth(expr, 0)
}

fn contains_radical_depth(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, _) => true,
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e)
                .is_some_and(|r| r.denom().to_i64().is_some_and(|d| d >= 2))
                || contains_radical_depth(b, depth + 1)
                || contains_radical_depth(e, depth + 1)
        }
        other => other.any_child(|c| contains_radical_depth(c, depth + 1)),
    }
}

pub(super) fn collect_abs(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            out.push(args[0].clone());
            collect_abs(&args[0], out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_abs(x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_abs(a, out);
            collect_abs(b, out);
        }
        _ => {}
    }
}

pub(super) fn replace_abs(expr: &Expr, negate: bool) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = replace_abs(&args[0], negate);
            if negate {
                Expr::mul(vec![Expr::int(-1), inner])
            } else {
                inner
            }
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_abs(x, negate)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_abs(x, negate)).collect()),
        Expr::Pow(a, b) => Expr::pow(replace_abs(a, negate), replace_abs(b, negate)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| replace_abs(x, negate)).collect()),
        other => other.clone(),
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
