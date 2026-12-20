//! Reduction and preimage helpers for fractional-power equations `a * P(x)^(m/n) + c = 0`.
#![forbid(unsafe_code)]

use super::super::poly_extract::rat_expr;
use crate::ast::{Expr, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly as P;

pub(super) fn monomial_affine_degree(p: &P) -> Option<(u32, Rat, Rat)> {
    let deg = p.degree()?;
    if deg == 0 || (1..deg).any(|k| !p.coeff(k).is_zero()) {
        return None;
    }
    Some((u32::try_from(deg).ok()?, p.coeff(deg), p.coeff(0)))
}

pub(super) fn reduction(
    p: &P,
    m: u32,
    n: u32,
    a: &Rat,
    c: &Rat,
    x: &SymbolId,
) -> Option<(P, Expr)> {
    let rhs = c.neg_val().checked_div(a).ok()?;
    if rhs.is_negative() && (m.is_multiple_of(2) || n.is_multiple_of(2)) {
        return None;
    }
    let rhs_pow_n = rhs.checked_pow(i32::try_from(n).ok()?).ok()?;
    let atom_for = |d: u32| {
        if d == 1 {
            Expr::Symbol(x.clone())
        } else {
            Expr::pow(Expr::Symbol(x.clone()), Expr::int(i64::from(d)))
        }
    };
    if m == 2 {
        let (d, pd, p0) = monomial_affine_degree(p)?;
        let lin = P::from_coeffs(vec![p0, pd]).ok()?;
        let poly = lin
            .checked_mul(&lin)
            .ok()?
            .checked_sub(&P::constant(rhs_pow_n))
            .ok()?;
        return Some((poly, atom_for(d)));
    }
    let k = crate::canon::eval::exact_nth_root_rat(&rhs_pow_n, m).ok()??;
    if m % 2 == 1 {
        if p.degree()? <= 2 {
            return Some((
                p.checked_sub(&P::constant(k)).ok()?,
                Expr::Symbol(x.clone()),
            ));
        }
        let (d, pd, p0) = monomial_affine_degree(p)?;
        let poly = P::from_coeffs(vec![p0.checked_sub(&k).ok()?, pd]).ok()?;
        return Some((poly, atom_for(d)));
    }
    let (d, pd, p0) = monomial_affine_degree(p)?;
    let lin = P::from_coeffs(vec![p0, pd]).ok()?;
    let k2 = k.checked_pow(2).ok()?;
    let poly = lin
        .checked_mul(&lin)
        .ok()?
        .checked_sub(&P::constant(k2))
        .ok()?;
    Some((poly, atom_for(d)))
}

pub(super) fn back(p: &P, m: u32, n: u32, t: &Q) -> Option<Vec<(Expr, bool)>> {
    if p.degree()? == 1 || (m % 2 == 1 && p.degree()? <= 2) {
        let ok = n % 2 == 1 || !p.eval_surd(t).ok()?.sign_real().ok()?.is_lt();
        return Some(vec![(t.to_expr(), ok)]);
    }
    let (d, pd, p0) = monomial_affine_degree(p)?;
    if !t.b().is_zero() {
        return None;
    }
    let tv = t.a();
    let p_val = pd.checked_mul(tv).ok()?.checked_add(&p0).ok()?;
    if n.is_multiple_of(2) && p_val.is_negative() {
        return Some(vec![]);
    }
    if tv.is_zero() {
        return Some(vec![(Expr::int(0), true)]);
    }
    if d.is_multiple_of(2) && tv.is_negative() {
        return Some(vec![]);
    }
    if d == 2 {
        let pos = Q::from_sqrt_rat(tv).ok()?;
        let neg = pos.checked_mul(&Q::from_rat(&Rat::from_i64(-1))).ok()?;
        return Some(vec![(pos.to_expr(), true), (neg.to_expr(), true)]);
    }
    let root = if let Some(exact) = crate::canon::eval::exact_nth_root_rat(tv, d).ok()? {
        rat_expr(&exact)
    } else if tv.is_negative() {
        Expr::mul(vec![
            Expr::int(-1),
            Expr::root(Expr::int(i64::from(d)), rat_expr(&tv.neg_val())),
        ])
    } else {
        Expr::root(Expr::int(i64::from(d)), rat_expr(tv))
    };
    Some(if d.is_multiple_of(2) {
        vec![
            (root.clone(), true),
            (Expr::mul(vec![Expr::int(-1), root]), true),
        ]
    } else {
        vec![(root, true)]
    })
}
