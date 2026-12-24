//! Independent TCB algebraic implication checks for additional radical shapes:
//! three square roots, sqrt-vs-cbrt, three cube roots, reciprocal roots,
//! cleared single `1/sqrt(D)` denominator + two-sqrt product, and monomial cube roots.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::num::{Int, Rat};

use super::filter_cert::matches_expected;
use super::numeric_eval::rat_expr;
use super::radical_imply::{
    collect_diff_terms, contains_radical, flatten_mul, scaled_root_rat, scaled_sqrt_rat, sum_expr,
};
use super::solution::difference_expr;
use super::{eval, exact_eval};

/// Returns true when `target = 0` is an algebraically certified consequence of `l1 = r1`.
pub(super) fn check(l1: &Expr, r1: &Expr, target: &Expr) -> bool {
    consequence_poly(l1, r1).is_some_and(|expected| matches_expected(target, &expected))
}

/// Returns an independent algebraic consequence `P(x)` such that `l1 = r1 => P(x) = 0`.
pub(super) fn consequence_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    three_sqrt_poly(l1, r1)
        .or_else(|| sqrt_eq_cbrt_poly(l1, r1))
        .or_else(|| three_cbrt_poly(l1, r1))
        .or_else(|| reciprocal_root_poly(l1, r1))
        .or_else(|| cleared_sqrt_prod_poly(l1, r1))
        .or_else(|| monomial_cbrt_poly(l1, r1))
        .or_else(|| super::single_sqrt_rat_verify::consequence_poly(l1, r1))
        .or_else(|| super::radical_power_subst_verify::consequence_poly(l1, r1))
        .or_else(|| super::radical_nested_verify::consequence_poly(l1, r1))
}

pub(super) fn split_three_sqrts(l1: &Expr, r1: &Expr) -> Option<(Expr, Expr, Expr, [i8; 3])> {
    let mut sqrts = Vec::new();
    for signed in collect_diff_terms(l1, r1) {
        let (c, rad) = scaled_sqrt_rat(&signed)?;
        let sq = c.checked_mul(&c).ok()?;
        let eff = if sq.is_one() {
            rad
        } else {
            Expr::mul(vec![rat_expr(&sq), rad])
        };
        sqrts.push((eff, if c.is_negative() { -1 } else { 1 }));
    }
    if sqrts.len() != 3 {
        return None;
    }
    let (a, s0) = sqrts.remove(0);
    let (b, s1) = sqrts.remove(0);
    let (c, s2) = sqrts.remove(0);
    Some((a, b, c, [s0, s1, s2]))
}

fn three_sqrt_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (a, b, c, _) = split_three_sqrts(l1, r1)?;
    let sum = Expr::add(vec![
        a.clone(),
        b.clone(),
        Expr::mul(vec![Expr::int(-1), c]),
    ]);
    Some(difference_expr(
        &Expr::pow(sum, Expr::int(2)),
        &Expr::mul(vec![Expr::int(4), a, b]),
    ))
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

pub(super) fn split_reciprocal_root(l1: &Expr, r1: &Expr) -> Option<(Expr, i64, i64, Vec<Rat>)> {
    let mut rad_terms = Vec::new();
    let mut const_sum = Rat::zero();
    for signed in collect_diff_terms(l1, r1) {
        if let Some(r) = exact_eval::constant_rational(&signed) {
            const_sum = const_sum.checked_add(&r).ok()?;
        } else {
            rad_terms.push(scaled_signed_root_pow(&signed)?);
        }
    }
    if rad_terms.len() != 2 {
        return None;
    }
    let (c1, b1, p1, q1) = rad_terms.remove(0);
    let (c2, b2, p2, q2) = rad_terms.remove(0);
    if q1 != q2 {
        return None;
    }
    let (a, b, base, p, deg) = if p1 == -p2 && p1 > 0 && eval::eval_diff_is_zero(&b1, &b2) {
        (c1, c2, b1, p1, q1)
    } else if p1 == -p2 && p2 > 0 && eval::eval_diff_is_zero(&b1, &b2) {
        (c2, c1, b2, p2, q1)
    } else if p1 == p2
        && p1 > 0
        && eval::eval_diff_is_zero(&Expr::mul(vec![b1.clone(), b2]), &Expr::int(1))
    {
        (c1, c2, b1, p1, q1)
    } else {
        return None;
    };
    let roots = solve_quad_rat(&a, &const_sum, &b, deg % 2 == 0 || p % 2 == 0)?;
    Some((base, deg, p, roots))
}

fn reciprocal_root_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (base, deg, p, roots) = split_reciprocal_root(l1, r1)?;
    if roots.is_empty() {
        return Some(Expr::int(1));
    }
    let d = i32::try_from(deg).ok()?;
    let bp = if p == 1 {
        base
    } else {
        Expr::pow(base, Expr::int(p))
    };
    let mut factors = Vec::with_capacity(roots.len());
    for t in roots {
        let td = t.checked_pow(d).ok()?;
        factors.push(difference_expr(&bp, &rat_expr(&td)));
    }
    Some(if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    })
}

fn scaled_signed_root_pow(expr: &Expr) -> Option<(Rat, Expr, i64, i64)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if found.is_none()
            && let Some(rp) = extract_root_pow(f)
        {
            found = Some(rp);
        } else {
            return None;
        }
    }
    let (base, p, q) = found?;
    (!coeff.is_zero() && !base.free_symbols().is_empty()).then_some((coeff, base, p, q))
}

fn extract_root_pow(expr: &Expr) -> Option<(Expr, i64, i64)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((args[0].clone(), 1, 2)),
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && let Expr::Int(v) = &args[0]
                && let Some(q) = v.to_i64().filter(|d| (3..=12).contains(d)) =>
        {
            if let Expr::Pow(b, e) = &args[1]
                && let Expr::Int(ev) = e.as_ref()
                && let Some(p) = ev.to_i64().filter(|p| (-6..=6).contains(p) && *p != 0)
            {
                return Some((b.as_ref().clone(), p, q));
            }
            Some((args[1].clone(), 1, q))
        }
        Expr::Pow(b, e) => {
            if let Expr::Int(ev) = e.as_ref()
                && *ev == Int::from_i64(-1)
                && let Some((base, p, q)) = extract_root_pow(b)
            {
                return Some((base, -p, q));
            }
            let r = exact_eval::constant_rational(e)?;
            let (p, q) = (r.numer().to_i64()?, r.denom().to_i64()?);
            ((-6..=6).contains(&p) && p != 0 && (2..=12).contains(&q))
                .then(|| (b.as_ref().clone(), p, q))
        }
        _ => None,
    }
}

fn solve_quad_rat(a: &Rat, b: &Rat, c: &Rat, positive_only: bool) -> Option<Vec<Rat>> {
    if a.is_zero() {
        return None;
    }
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&Rat::from_i64(4).checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let sr = exact_rat_sqrt(&disc)?;
    let two_a = Rat::from_i64(2).checked_mul(a).ok()?;
    let r1 = b
        .neg_val()
        .checked_add(&sr)
        .ok()?
        .checked_div(&two_a)
        .ok()?;
    let r2 = b
        .neg_val()
        .checked_sub(&sr)
        .ok()?
        .checked_div(&two_a)
        .ok()?;
    let mut out = Vec::new();
    for r in [r1, r2] {
        if r.is_zero() || (positive_only && !r.is_positive()) {
            continue;
        }
        if !out.contains(&r) {
            out.push(r);
        }
    }
    Some(out)
}

fn exact_rat_sqrt(r: &Rat) -> Option<Rat> {
    if r.is_zero() {
        return Some(Rat::zero());
    }
    if r.is_negative() {
        return None;
    }
    let n = r.numer().to_i64()?;
    let d = r.denom().to_i64()?;
    let sn = (n as f64).sqrt().round() as i64;
    let sd = (d as f64).sqrt().round() as i64;
    if sn.checked_mul(sn) == Some(n) && sd.checked_mul(sd) == Some(d) && sd > 0 {
        Rat::from_i64(sn).checked_div(&Rat::from_i64(sd)).ok()
    } else {
        None
    }
}

pub(super) struct ClearedSqrtProd {
    pub(super) factor: Expr,
    pub(super) rad_a: Expr,
    pub(super) rad_b: Option<Expr>,
    pub(super) rhs: Expr,
    pub(super) denom_guard: Option<Expr>,
}

pub(super) fn split_cleared_sqrt_prod(l1: &Expr, r1: &Expr) -> Option<ClearedSqrtProd> {
    let raw_terms = collect_diff_terms(l1, r1);
    let mut denom_rad: Option<Expr> = None;
    for t in &raw_terms {
        if let Some(d) = find_sqrt_denom(t) {
            match &denom_rad {
                None => denom_rad = Some(d),
                Some(prev) if eval::eval_diff_is_zero(prev, &d) => {}
                Some(_) => return None,
            }
        }
    }
    let cleared: Vec<Expr> = if let Some(ref d) = denom_rad {
        raw_terms.iter().map(|t| mul_by_sqrt(t, d)).collect()
    } else {
        raw_terms
    };
    let (mut prod, mut rest) = (None, Vec::new());
    for t in cleared {
        if let Some(ps) = split_prod_sqrts(&t) {
            if prod.is_some() {
                return None;
            }
            prod = Some(ps);
        } else if contains_radical(&t) {
            return None;
        } else {
            rest.push(t);
        }
    }
    let (factor, rad_a, rad_b) = prod?;
    if denom_rad.is_none() && rad_b.is_none() {
        return None;
    }
    Some(ClearedSqrtProd {
        factor,
        rad_a,
        rad_b,
        rhs: Expr::mul(vec![Expr::int(-1), sum_expr(rest)]),
        denom_guard: denom_rad,
    })
}

fn cleared_sqrt_prod_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let sp = split_cleared_sqrt_prod(l1, r1)?;
    let mut lhs = vec![Expr::pow(sp.factor, Expr::int(2)), sp.rad_a];
    if let Some(rb) = sp.rad_b {
        lhs.push(rb);
    }
    Some(difference_expr(
        &Expr::mul(lhs),
        &Expr::pow(sp.rhs, Expr::int(2)),
    ))
}

fn find_sqrt_denom(expr: &Expr) -> Option<Expr> {
    let mut items = Vec::new();
    flatten_mul(expr, &mut items);
    for f in items {
        if let Expr::Pow(b, e) = f
            && matches!(e.as_ref(), Expr::Int(v) if *v == Int::from_i64(-1))
            && let Expr::Func(FuncKind::Sqrt, args) = b.as_ref()
            && args.len() == 1
        {
            return Some(args[0].clone());
        }
    }
    None
}

fn mul_by_sqrt(term: &Expr, d: &Expr) -> Expr {
    let mut items = Vec::new();
    flatten_mul(term, &mut items);
    let mut out = Vec::new();
    let mut consumed = false;
    for f in items {
        if !consumed
            && let Expr::Pow(b, e) = f
            && matches!(e.as_ref(), Expr::Int(v) if *v == Int::from_i64(-1))
            && let Expr::Func(FuncKind::Sqrt, args) = b.as_ref()
            && args.len() == 1
            && eval::eval_diff_is_zero(&args[0], d)
        {
            consumed = true;
            continue;
        }
        if !consumed
            && let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
            && eval::eval_diff_is_zero(&args[0], d)
        {
            consumed = true;
            out.push(d.clone());
            continue;
        }
        out.push(f.clone());
    }
    if !consumed {
        out.push(Expr::func(FuncKind::Sqrt, vec![d.clone()]));
    }
    match out.len() {
        0 => Expr::int(1),
        1 => out.remove(0),
        _ => Expr::mul(out),
    }
}

fn split_prod_sqrts(expr: &Expr) -> Option<(Expr, Expr, Option<Expr>)> {
    let mut items = Vec::new();
    flatten_mul(expr, &mut items);
    let (mut sqrts, mut rest) = (Vec::new(), Vec::new());
    for f in items {
        if let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
        {
            sqrts.push(args[0].clone());
        } else if contains_radical(f) {
            return None;
        } else {
            rest.push(f.clone());
        }
    }
    if sqrts.is_empty() || sqrts.len() > 2 {
        return None;
    }
    let rad_a = sqrts.remove(0);
    let rad_b = sqrts.pop();
    let factor = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    Some((factor, rad_a, rad_b))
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
