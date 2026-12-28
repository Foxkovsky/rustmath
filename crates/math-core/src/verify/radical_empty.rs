//! Independent TCB emptiness certification and exact `QuadSurd` point evaluation
//! for extended radical equations (including general two-sqrt, sqrt-vs-cbrt,
//! three-cbrt, and monomial cube-root equations).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::obligations::VerificationContext;
use super::radical_imply::{collect_diff_terms, contains_radical, scaled_sqrt_rat, sum_expr};
use super::radical_imply_ext::{split_monomial_cbrt, split_sqrt_eq_cbrt, split_three_cbrts};
use super::{exact_eval, interval_scan, radical_imply, rational_eval};

fn consequence_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    radical_imply::split_two_sqrts(l1, r1)
        .map(|(a, b, c)| interval_scan::sqrt_sum_square(&a, &b, &c))
        .or_else(|| radical_imply::product_sqrt_poly(l1, r1))
        .or_else(|| radical_imply::two_cbrt_poly(l1, r1))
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
    interval_scan::all_excluded(ctx, &var, &numer, |root| {
        exact_eval::eval_at_point(ctx.original_problem, &var, root).is_some_and(|v| !v.is_zero())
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
    if let Some(res) = check_two_sqrt(left, right, var, point) {
        return Some(res);
    }
    if let Some((a, b, same_sign)) = split_sqrt_eq_cbrt(left, right) {
        return check_sqrt_eq_cbrt(&a, &b, same_sign, var, point);
    }
    if let Some((u, v, w)) = split_three_cbrts(left, right) {
        return check_three_cbrt(&u, &v, &w, var, point);
    }
    if let Some((lc, rc)) = split_monomial_cbrt(left, right) {
        let vl = eval_rat(&lc, var, point)?;
        let vr = eval_rat(&rc, var, point)?;
        return Some(vl == vr);
    }
    None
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
