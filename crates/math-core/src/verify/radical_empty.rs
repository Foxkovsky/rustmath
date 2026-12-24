//! Independent TCB emptiness certification and exact `QuadSurd` point evaluation
//! for extended radical equations (including general two-sqrt, three-sqrt,
//! sqrt-vs-cbrt, three-cbrt, reciprocal roots, and cleared sqrt-product equations).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::obligations::VerificationContext;
use super::radical_imply::{collect_diff_terms, contains_radical, scaled_sqrt_rat, sum_expr};
use super::radical_imply_ext::{
    split_cleared_sqrt_prod, split_monomial_cbrt, split_reciprocal_root, split_sqrt_eq_cbrt,
    split_three_cbrts, split_three_sqrts,
};
use super::{eval, exact_eval, interval_scan, radical_imply, rational_eval, sturm};

fn consequence_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    if radical_imply::has_abs(l1) || radical_imply::has_abs(r1) {
        let mut inners = Vec::new();
        radical_imply::collect_abs(l1, &mut inners);
        radical_imply::collect_abs(r1, &mut inners);
        let first = inners.first()?;
        if inners.iter().any(|e| !eval::eval_diff_is_zero(e, first)) {
            return None;
        }
        let pp = radical_imply::branch_poly(
            &radical_imply::replace_abs(l1, false),
            &radical_imply::replace_abs(r1, false),
        )?;
        let np = radical_imply::branch_poly(
            &radical_imply::replace_abs(l1, true),
            &radical_imply::replace_abs(r1, true),
        )?;
        return Some(Expr::mul(vec![pp, np]));
    }
    radical_imply::split_two_sqrts(l1, r1)
        .map(|(a, b, c)| interval_scan::sqrt_sum_square(&a, &b, &c))
        .or_else(|| radical_imply::product_sqrt_poly(l1, r1))
        .or_else(|| radical_imply::quartic_quad_poly(l1, r1))
        .or_else(|| radical_imply::two_cbrt_poly(l1, r1))
        .or_else(|| {
            let (base, p, q, rhs) = radical_imply::split_frac_pow(l1, r1)?;
            Some(super::solution::difference_expr(
                &Expr::pow(base, Expr::int(p)),
                &Expr::pow(rhs, Expr::int(q)),
            ))
        })
        .or_else(|| super::radical_imply_ext::consequence_poly(l1, r1))
}

/// Certifies that `left = right` has NO real solutions by extracting a certified
/// polynomial consequence `P(x)`, checking Sturm real-root completeness, and
/// confirming every real root fails either the intrinsic domain or the equation.
pub(super) fn proves_empty(ctx: &VerificationContext<'_>, left: &Expr, right: &Expr) -> bool {
    let Some(var) = super::obligations::target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some(poly) = consequence_poly(left, right) else {
        return false;
    };
    let Some((numer, _)) = rational_eval::univariate_fraction(&poly, &Expr::int(0), &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    if sturm::real_root_count(&numer) == Ok(0) {
        return true;
    }
    let Some(roots) = interval_scan::roots_of(&numer) else {
        return false;
    };
    if sturm::real_root_count(&numer) != Ok(roots.len()) {
        return false;
    }
    roots.iter().all(|root| {
        !interval_scan::in_intrinsic_domain(ctx, &var, root)
            || exact_eval::eval_at_point(ctx.original_problem, &var, root)
                .is_some_and(|v| !v.is_zero())
            || satisfies_at_surd(left, right, &var, root) == Some(false)
    })
}

/// Exact `QuadSurd` satisfaction predicate for radical equations whose radicands
/// are rational functions of `var`, avoiding nested surds and irrational cube roots.
pub(super) fn satisfies_at_surd(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    if radical_imply::has_abs(left) || radical_imply::has_abs(right) {
        let mut inners = Vec::new();
        radical_imply::collect_abs(left, &mut inners);
        radical_imply::collect_abs(right, &mut inners);
        let first = inners.first()?;
        if inners.iter().any(|e| !eval::eval_diff_is_zero(e, first)) {
            return None;
        }
        let neg = eval_rat(first, var, point)?.sign_real().ok()? == Ordering::Less;
        return satisfies_at_surd(
            &radical_imply::replace_abs(left, neg),
            &radical_imply::replace_abs(right, neg),
            var,
            point,
        );
    }
    if let Some(res) = check_single_sqrt_rational(left, right, var, point) {
        return Some(res);
    }
    if let Some(res) = check_two_sqrt(left, right, var, point) {
        return Some(res);
    }
    if let Some((a, b, c, signs)) = split_three_sqrts(left, right) {
        return check_three_sqrt(&a, &b, &c, signs, var, point);
    }
    if let Some((a, b, same_sign)) = split_sqrt_eq_cbrt(left, right) {
        return check_sqrt_eq_cbrt(&a, &b, same_sign, var, point);
    }
    if let Some((u, v, w)) = split_three_cbrts(left, right) {
        return check_three_cbrt(&u, &v, &w, var, point);
    }
    if let Some((base, deg, p, roots)) = split_reciprocal_root(left, right) {
        return check_reciprocal_root(&base, deg, p, &roots, var, point);
    }
    if let Some(sp) = split_cleared_sqrt_prod(left, right) {
        return check_cleared_sqrt_prod(&sp, var, point);
    }
    if let Some((lc, rc)) = split_monomial_cbrt(left, right) {
        let vl = eval_rat(&lc, var, point)?;
        let vr = eval_rat(&rc, var, point)?;
        return Some(vl == vr);
    }
    super::radical_nested_verify::satisfies_at_surd(left, right, var, point)
}

fn eval_rat(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    let (numer, denom) = rational_eval::univariate_fraction(expr, &Expr::int(0), var)?;
    let d = denom.eval_surd(point).ok()?;
    if d.is_zero() {
        return None;
    }
    let n = numer.eval_surd(point).ok()?;
    n.checked_div(&d).ok()
}

fn check_two_sqrt(left: &Expr, right: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<bool> {
    let (mut sqrts, mut rest) = (Vec::new(), Vec::new());
    for signed in collect_diff_terms(left, right) {
        if let Some((c, rad)) = scaled_sqrt_rat(&signed) {
            sqrts.push((c, rad));
        } else if contains_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    if sqrts.len() != 2 {
        return None;
    }
    let ((mut c1, r1), (mut c2, r2)) = (sqrts.remove(0), sqrts.remove(0));
    let mut rhs = Expr::mul(vec![Expr::int(-1), sum_expr(rest)]);
    if c1.is_negative() {
        c1 = c1.neg_val();
        c2 = c2.neg_val();
        rhs = Expr::mul(vec![Expr::int(-1), rhs]);
    }
    let a = eval_rat(&r1, var, point)?
        .checked_mul(&QuadSurd::from_rat(&c1.checked_mul(&c1).ok()?))
        .ok()?;
    let b = eval_rat(&r2, var, point)?
        .checked_mul(&QuadSurd::from_rat(&c2.checked_mul(&c2).ok()?))
        .ok()?;
    let c = eval_rat(&rhs, var, point)?;
    if a.sign_real().ok()? == Ordering::Less || b.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    let c2_val = c.checked_pow(2).ok()?;
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    if !c2.is_negative() {
        if c.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        let sum = c2_val.checked_sub(&a).ok()?.checked_sub(&b).ok()?;
        return Some(
            sum.sign_real().ok()? != Ordering::Less
                && sum.checked_pow(2).ok()? == four.checked_mul(&a).ok()?.checked_mul(&b).ok()?,
        );
    }
    let (lhs, rhs_rad) = if c.sign_real().ok()? != Ordering::Less {
        (a, b)
    } else {
        (b, a)
    };
    let diff = lhs.checked_sub(&rhs_rad).ok()?.checked_sub(&c2_val).ok()?;
    Some(
        diff.sign_real().ok()? != Ordering::Less
            && diff.checked_pow(2).ok()?
                == four.checked_mul(&rhs_rad).ok()?.checked_mul(&c2_val).ok()?,
    )
}

fn check_three_sqrt(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    signs: [i8; 3],
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let vals = [
        eval_rat(a, var, point)?,
        eval_rat(b, var, point)?,
        eval_rat(c, var, point)?,
    ];
    if vals
        .iter()
        .any(|v| v.sign_real().ok() == Some(Ordering::Less))
    {
        return Some(false);
    }
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for (v, s) in vals.into_iter().zip(signs) {
        if s > 0 {
            pos.push(v);
        } else {
            neg.push(v);
        }
    }
    if pos.is_empty() || neg.is_empty() {
        return Some(pos.iter().chain(neg.iter()).all(QuadSurd::is_zero));
    }
    let (pair, single) = if pos.len() == 2 {
        ((&pos[0], &pos[1]), &neg[0])
    } else {
        ((&neg[0], &neg[1]), &pos[0])
    };
    let diff = single.checked_sub(pair.0).ok()?.checked_sub(pair.1).ok()?;
    if diff.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    Some(diff.checked_pow(2).ok()? == four.checked_mul(pair.0).ok()?.checked_mul(pair.1).ok()?)
}

fn check_sqrt_eq_cbrt(
    a: &Expr,
    b: &Expr,
    same_sign: bool,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let va = eval_rat(a, var, point)?;
    let vb = eval_rat(b, var, point)?;
    let (sa, sb) = (va.sign_real().ok()?, vb.sign_real().ok()?);
    if sa == Ordering::Less {
        return Some(false);
    }
    if sa == Ordering::Equal {
        return Some(sb == Ordering::Equal);
    }
    let expected = if same_sign {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    Some(sb == expected && va.checked_pow(3).ok()? == vb.checked_pow(2).ok()?)
}

fn check_three_cbrt(
    u: &Expr,
    v: &Expr,
    w: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let vu = eval_rat(u, var, point)?;
    let vv = eval_rat(v, var, point)?;
    let vw = eval_rat(w, var, point)?;
    let sum = vu.checked_add(&vv).ok()?.checked_add(&vw).ok()?;
    let rhs = QuadSurd::from_rat(&Rat::from_i64(27))
        .checked_mul(&vu)
        .ok()?
        .checked_mul(&vv)
        .ok()?
        .checked_mul(&vw)
        .ok()?;
    if sum.checked_pow(3).ok()? != rhs {
        return Some(false);
    }
    Some((vu.is_zero() && vv.is_zero() && vw.is_zero()) || !(vu == vv && vv == vw))
}

fn check_reciprocal_root(
    base: &Expr,
    deg: i64,
    p: i64,
    roots: &[Rat],
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let val = eval_rat(base, var, point)?;
    let s = val.sign_real().ok()?;
    if s == Ordering::Equal || (deg % 2 == 0 && s == Ordering::Less) {
        return Some(false);
    }
    let pu = u32::try_from(p).ok()?;
    let di = i32::try_from(deg).ok()?;
    let vp = val.checked_pow(pu).ok()?;
    for t in roots {
        let sign_ok = if deg % 2 == 0 || p % 2 == 0 {
            t.is_positive()
        } else {
            (s == Ordering::Greater && t.is_positive()) || (s == Ordering::Less && t.is_negative())
        };
        if !sign_ok {
            continue;
        }
        let td = QuadSurd::from_rat(&t.checked_pow(di).ok()?);
        if vp == td {
            return Some(true);
        }
    }
    Some(false)
}

fn check_cleared_sqrt_prod(
    sp: &super::radical_imply_ext::ClearedSqrtProd,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    if let Some(ref d) = sp.denom_guard
        && eval_rat(d, var, point)?.sign_real().ok()? != Ordering::Greater
    {
        return Some(false);
    }
    let vf = eval_rat(&sp.factor, var, point)?;
    let va = eval_rat(&sp.rad_a, var, point)?;
    let vr = eval_rat(&sp.rhs, var, point)?;
    if va.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    let mut prod_rad = va;
    if let Some(ref rb) = sp.rad_b {
        let vb = eval_rat(rb, var, point)?;
        if vb.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        prod_rad = prod_rad.checked_mul(&vb).ok()?;
    }
    if vf.is_zero() || prod_rad.is_zero() {
        return Some(vr.is_zero());
    }
    if vf.sign_real().ok()? != vr.sign_real().ok()? {
        return Some(false);
    }
    Some(vf.checked_pow(2).ok()?.checked_mul(&prod_rad).ok()? == vr.checked_pow(2).ok()?)
}

fn split_sqrt_factor(term: &Expr, var: &SymbolId) -> Option<(Expr, Expr, bool)> {
    let items: &[Expr] = match term {
        Expr::Mul(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut found: Option<(Expr, bool)> = None;
    let mut coeff = Vec::new();
    for item in items {
        let rad = match item {
            Expr::Func(crate::ast::FuncKind::Sqrt, a)
                if a.len() == 1 && a[0].free_symbols().contains(var) =>
            {
                Some((a[0].clone(), false))
            }
            Expr::Pow(b, e) if exact_eval::constant_rational(e) == Some(Rat::from_i64(-1)) => {
                match b.as_ref() {
                    Expr::Func(crate::ast::FuncKind::Sqrt, a)
                        if a.len() == 1 && a[0].free_symbols().contains(var) =>
                    {
                        Some((a[0].clone(), true))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some((r, inv)) = rad {
            if found.is_some() {
                return None;
            }
            found = Some((r, inv));
        } else if contains_radical(item) {
            return None;
        } else {
            coeff.push(item.clone());
        }
    }
    let (r, inv) = found?;
    let c = if coeff.is_empty() {
        Expr::int(1)
    } else if coeff.len() == 1 {
        coeff.remove(0)
    } else {
        Expr::mul(coeff)
    };
    Some((c, r, inv))
}

fn rhs_sign_and_sq(rhs: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<(Ordering, QuadSurd)> {
    if !contains_radical(rhs) {
        let v = eval_rat(rhs, var, point)?;
        return Some((v.sign_real().ok()?, v.checked_pow(2).ok()?));
    }
    if !rhs.free_symbols().is_empty() {
        return None;
    }
    let cs = exact_eval::constant_expr_value(rhs)?;
    if !cs.a().is_zero() {
        return None;
    }
    let sq = cs
        .b()
        .checked_mul(cs.b())
        .ok()?
        .checked_mul(&Rat::from_int(cs.d().clone()))
        .ok()?;
    Some((cs.sign_real().ok()?, QuadSurd::from_rat(&sq)))
}

fn check_single_sqrt_rational(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let (mut rad, mut num_terms, mut inv_terms, mut rest) =
        (None::<Expr>, Vec::new(), Vec::new(), Vec::new());
    for term in collect_diff_terms(left, right) {
        if let Some((c, r, inv)) = split_sqrt_factor(&term, var) {
            if rad
                .as_ref()
                .is_some_and(|prev| !eval::eval_diff_is_zero(prev, &r))
            {
                return None;
            }
            if rad.is_none() {
                rad = Some(r);
            }
            if inv {
                inv_terms.push(c);
            } else {
                num_terms.push(c);
            }
        } else if contains_radical(&term) && term.free_symbols().contains(var) {
            return None;
        } else {
            rest.push(term);
        }
    }
    let g = rad?;
    let rhs = Expr::mul(vec![Expr::int(-1), sum_expr(rest)]);
    let (rhs_sign, rhs_sq) = rhs_sign_and_sq(&rhs, var, point)?;
    let gv = eval_rat(&g, var, point)?;
    let gs = gv.sign_real().ok()?;
    if gs == Ordering::Less || (gs == Ordering::Equal && !inv_terms.is_empty()) {
        return Some(false);
    }
    if gs == Ordering::Equal {
        return Some(rhs_sign == Ordering::Equal && rhs_sq.is_zero());
    }
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mv = if num_terms.is_empty() {
        zero.clone()
    } else {
        eval_rat(&sum_expr(num_terms), var, point)?
    };
    let nv = if inv_terms.is_empty() {
        zero
    } else {
        eval_rat(&sum_expr(inv_terms), var, point)?
    };
    let num = mv.checked_mul(&gv).ok()?.checked_add(&nv).ok()?;
    if num.sign_real().ok()? != rhs_sign {
        return Some(false);
    }
    Some(num.checked_pow(2).ok()? == rhs_sq.checked_mul(&gv).ok()?)
}
