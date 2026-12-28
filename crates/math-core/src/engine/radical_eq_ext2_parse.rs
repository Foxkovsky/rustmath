//! Parsers for additional extended radical equation shapes (`ExtForm2`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind};
use crate::canon::{canon, canon_expand};
use crate::num::Int;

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
        .or_else(|| parse_cleared_sqrt_prod(left, right))
        .or_else(|| parse_monomial_cbrt(left, right))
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
