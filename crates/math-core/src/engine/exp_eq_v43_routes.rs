//! Grouped two-base route for `exp_eq_v43`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exp_eq_v43_helpers::{affine_expr, base_primes, flatten_add_signed, flatten_mul};
use super::super::exp_subst_common::{eval_const_rat, rat_prime_vec, scale_vec, vec_to_const_rat};

fn extract_scaled_pow<'a>(
    term: &'a Expr,
    scale: Rat,
    var: &SymbolId,
) -> Option<(Rat, Option<(&'a Expr, &'a Expr)>)> {
    let mut fs = Vec::new();
    flatten_mul(term, &mut fs);
    let (mut coeff, mut pow) = (scale, None);
    for f in fs {
        if let Some(r) = eval_const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return None;
        }
    }
    Some((coeff, pow))
}

fn collect_two_base_groups(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<(i64, UniPoly, Rat)>> {
    let mut raw = Vec::new();
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    let mut groups: Vec<(i64, UniPoly, Rat)> = Vec::new();
    for (s, term) in raw {
        let (mut c, pow) = extract_scaled_pow(&term, s, var)?;
        let (base, exp) = pow?;
        let bp = base_primes(base)?;
        let (&p, m) = (bp.len() == 1).then(|| bp.iter().next()).flatten()?;
        let poly = UniPoly::from_expr(exp, var).ok()??;
        if !(1..=2).contains(&poly.degree()?) {
            return None;
        }
        let sh = poly.coeff(0);
        if !sh.is_zero() {
            c = c
                .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &sh)?)?)
                .ok()?;
        }
        let u = poly
            .checked_sub(&UniPoly::constant(sh))
            .ok()?
            .checked_scale(m)
            .ok()?;
        if let Some(e) = groups.iter_mut().find(|(gp, gu, _)| *gp == p && *gu == u) {
            e.2 = e.2.checked_add(&c).ok()?;
        } else {
            groups.push((p, u, c));
        }
    }
    groups.retain(|(_, _, c)| !c.is_zero());
    Some(groups)
}

pub(super) fn try_two_base_grouped(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Vec<Expr>, Vec<Expr>)> {
    let groups = collect_two_base_groups(left, right, var)?;
    let [(p1, u1, c1), (p2, u2, c2)] = groups.as_slice() else {
        return None;
    };
    let ratio = c2.neg_val().checked_div(c1).ok()?;
    let vr = (*p1 != *p2 && ratio.is_positive())
        .then(|| rat_prime_vec(&ratio))
        .flatten()?;
    if vr.keys().any(|k| *k != *p1 && *k != *p2) {
        return None;
    }
    let a = u1
        .checked_sub(&UniPoly::constant(
            vr.get(p1).cloned().unwrap_or_else(Rat::zero),
        ))
        .ok()?;
    let b = u2
        .checked_add(&UniPoly::constant(
            vr.get(p2).cloned().unwrap_or_else(Rat::zero),
        ))
        .ok()?;
    let g = a.checked_gcd(&b).ok()?;
    let (a1, b1) = (a.checked_div_rem(&g).ok()?.0, b.checked_div_rem(&g).ok()?.0);
    if a1.degree().unwrap_or(0) > 1 || b1.degree().unwrap_or(0) > 1 {
        return None;
    }
    let mut out: Vec<Expr> = super::super::ineq_roots::roots_of(&g)
        .ok()?
        .into_iter()
        .map(|s| s.to_expr())
        .collect();
    let (aa1, aa0, bb1, bb0) = (a1.coeff(1), a1.coeff(0), b1.coeff(1), b1.coeff(0));
    if aa1.is_zero() && !bb1.is_zero() {
        let inv = bb1.checked_recip().ok()?;
        out.push(affine_expr(
            &bb0.neg_val().checked_mul(&inv).ok()?,
            &aa0.checked_mul(&inv).ok()?,
            Expr::log(Expr::int(*p1), Expr::int(*p2)),
        ));
    } else if bb1.is_zero() && !aa1.is_zero() {
        let inv = aa1.checked_recip().ok()?;
        out.push(affine_expr(
            &aa0.neg_val().checked_mul(&inv).ok()?,
            &bb0.checked_mul(&inv).ok()?,
            Expr::log(Expr::int(*p2), Expr::int(*p1)),
        ));
    } else {
        return None;
    }
    Some((out, vec![Expr::int(4)]))
}
