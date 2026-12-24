//! Parsers for additional extended radical equation shapes (`ExtForm2`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};

use super::poly_extract::rat_expr;
use super::radical_eq_ext::{
    collect_diff_terms, flatten_mul, scaled_any_root, scaled_sqrt_flat, sum_expr,
};
use super::radical_eq_ext2::ExtForm2;

/// Parses additional extended radical shapes from `left = right`.
pub(super) fn parse(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    parse_three_sqrt(left, right)
        .or_else(|| parse_sqrt_eq_cbrt(left, right))
        .or_else(|| parse_three_cbrt(left, right))
        .or_else(|| parse_reciprocal_root(left, right))
        .or_else(|| parse_cleared_sqrt_prod(left, right))
        .or_else(|| parse_monomial_cbrt(left, right))
        .or_else(|| {
            super::single_sqrt_rat::single_sqrt_rational_poly(left, right).map(|poly| {
                ExtForm2::SingleSqrtRational {
                    left: left.clone(),
                    right: right.clone(),
                    poly,
                }
            })
        })
        .or_else(|| {
            super::radical_power_subst::power_subst_poly(left, right).map(|poly| {
                ExtForm2::PowerSubst {
                    left: left.clone(),
                    right: right.clone(),
                    poly,
                }
            })
        })
        .or_else(|| super::radical_nested::parse(left, right).map(ExtForm2::NestedSqrt))
}

fn parse_three_sqrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let mut sqrts = Vec::new();
    for signed in collect_diff_terms(left, right) {
        let (c, rad) = scaled_sqrt_flat(&signed)?;
        let sq = c.checked_mul(&c).ok()?;
        let eff = if sq.is_one() {
            rad
        } else {
            canon(&Expr::mul(vec![rat_expr(&sq), rad])).ok()?
        };
        let sign = if c.is_negative() { -1 } else { 1 };
        sqrts.push((eff, sign));
    }
    if sqrts.len() != 3 {
        return None;
    }
    let (a, s0) = sqrts.remove(0);
    let (b, s1) = sqrts.remove(0);
    let (c, s2) = sqrts.remove(0);
    Some(ExtForm2::ThreeSqrt {
        a,
        b,
        c,
        signs: [s0, s1, s2],
    })
}

fn parse_sqrt_eq_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let terms = collect_diff_terms(left, right);
    if terms.len() != 2 {
        return None;
    }
    let (mut sq, mut cb) = (None, None);
    for t in terms {
        if let Some((c, r)) = scaled_sqrt_flat(&t) {
            if sq.is_some() {
                return None;
            }
            sq = Some((c, r));
        } else if let Some((c, 3, r)) = scaled_any_root(&t) {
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
        canon(&Expr::mul(vec![rat_expr(&c1_sq), r1])).ok()?
    };
    let b = if c2_cube.is_one() {
        r2
    } else {
        canon(&Expr::mul(vec![rat_expr(&c2_cube), r2])).ok()?
    };
    let same_sign = c1.is_negative() != c2.is_negative();
    Some(ExtForm2::SqrtEqCbrt { a, b, same_sign })
}

fn parse_three_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let mut terms = Vec::new();
    for signed in collect_diff_terms(left, right) {
        let (c, 3, rad) = scaled_any_root(&signed)? else {
            return None;
        };
        let c3 = c.checked_pow(3).ok()?;
        let eff = if c3.is_one() {
            rad
        } else {
            canon(&Expr::mul(vec![rat_expr(&c3), rad])).ok()?
        };
        terms.push(eff);
    }
    if terms.len() != 3 {
        return None;
    }
    Some(ExtForm2::ThreeCbrt {
        u: terms.remove(0),
        v: terms.remove(0),
        w: terms.remove(0),
    })
}

pub(super) fn parse_reciprocal_root(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let mut rad_terms: Vec<(Rat, Expr, i64, i64)> = Vec::new();
    let mut const_sum = Rat::zero();
    for signed in collect_diff_terms(left, right) {
        if let Some(r) = as_rat(&signed).or_else(|| canon(&signed).ok().and_then(|c| as_rat(&c))) {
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
    let (a, b, base, p, deg) = if p1 == -p2 && p1 > 0 && expr_eq(&b1, &b2) {
        (c1, c2, b1, p1, q1)
    } else if p1 == -p2 && p2 > 0 && expr_eq(&b1, &b2) {
        (c2, c1, b2, p2, q1)
    } else if p1 == p2 && p1 > 0 && is_reciprocal_expr(&b1, &b2) {
        (c1, c2, b1, p1, q1)
    } else {
        return None;
    };
    let roots = solve_quad_rat(&a, &const_sum, &b, deg % 2 == 0 || p % 2 == 0)?;
    Some(ExtForm2::ReciprocalRoot {
        base,
        deg,
        p,
        roots,
    })
}

fn scaled_signed_root_pow(expr: &Expr) -> Option<(Rat, Expr, i64, i64)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = as_rat(f) {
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
            let r = as_rat(e).or_else(|| canon(e).ok().and_then(|c| as_rat(&c)))?;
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

pub(super) fn expr_eq(a: &Expr, b: &Expr) -> bool {
    if canon_expand(a).ok() == canon_expand(b).ok() {
        return true;
    }
    let syms = a.free_symbols();
    if syms.len() == 1
        && let Some(var) = syms.iter().next()
        && let Ok(Some(form)) = crate::poly::rational::extract_rational(
            &Expr::add(vec![a.clone(), Expr::mul(vec![Expr::int(-1), b.clone()])]),
            var,
        )
    {
        return form.numer.is_zero();
    }
    false
}

fn is_reciprocal_expr(a: &Expr, b: &Expr) -> bool {
    if canon_expand(&Expr::mul(vec![a.clone(), b.clone()])).ok() == Some(Expr::int(1)) {
        return true;
    }
    let syms = a.free_symbols();
    if syms.len() == 1
        && let Some(var) = syms.iter().next()
        && let Ok(Some(form)) = crate::poly::rational::extract_rational(
            &Expr::add(vec![Expr::mul(vec![a.clone(), b.clone()]), Expr::int(-1)]),
            var,
        )
    {
        return form.numer.is_zero();
    }
    false
}

fn parse_cleared_sqrt_prod(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let raw_terms = collect_diff_terms(left, right);
    let mut denom_rad: Option<Expr> = None;
    for t in &raw_terms {
        if let Some(d) = find_sqrt_denom(t) {
            match &denom_rad {
                None => denom_rad = Some(d),
                Some(prev) if expr_eq(prev, &d) => {}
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
        } else if super::classify_helpers::contains_any_radical(&t) {
            return None;
        } else {
            rest.push(t);
        }
    }
    let (factor, rad_a, rad_b) = prod?;
    if denom_rad.is_none() && rad_b.is_none() {
        return None;
    }
    let rhs = canon(&Expr::mul(vec![Expr::int(-1), sum_expr(rest)])).ok()?;
    Some(ExtForm2::ProdTwoSqrt {
        factor,
        rad_a,
        rad_b,
        rhs,
        denom_guard: denom_rad,
    })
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
    let (mut out, mut consumed) = (Vec::new(), false);
    for f in items {
        if !consumed
            && let Expr::Pow(b, e) = f
            && matches!(e.as_ref(), Expr::Int(v) if *v == Int::from_i64(-1))
            && let Expr::Func(FuncKind::Sqrt, args) = b.as_ref()
            && args.len() == 1
            && expr_eq(&args[0], d)
        {
            consumed = true;
            continue;
        }
        if !consumed
            && let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
            && expr_eq(&args[0], d)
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
        } else if super::classify_helpers::contains_any_radical(f) {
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

fn parse_monomial_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let (l_cube, l_has) = cube_monomial(left)?;
    let (r_cube, r_has) = cube_monomial(right)?;
    if !l_has && !r_has {
        return None;
    }
    Some(ExtForm2::MonomialCbrt {
        lhs_cube: canon(&l_cube).ok()?,
        rhs_cube: canon(&r_cube).ok()?,
    })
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
        } else if super::classify_helpers::contains_any_radical(f) {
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
