//! Grouped two-base verification route for `exp_eq_v43_verify`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_prime_vec, scale_vec, vec_to_const_rat,
};
use super::super::interval_roots;
use super::{affine_expr, ext};

type TwoBaseGroups = Vec<(i64, UniPoly, Rat)>;

fn collect_two_base_groups(left: &Expr, right: &Expr, var: &SymbolId) -> Option<TwoBaseGroups> {
    let (mut raw, mut groups): (Vec<(Rat, Expr)>, TwoBaseGroups) = (Vec::new(), Vec::new());
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    for (s, term) in raw {
        let (mut c, pow) = ext::extract_scaled_pow(&term, s, var)?;
        let (base, exp) = pow?;
        let bp = const_base_primes(&base)?;
        let (&p, m) = (bp.len() == 1).then(|| bp.iter().next()).flatten()?;
        let poly = UniPoly::from_expr(&exp, var).ok()??;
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

pub(super) fn derive_two_base(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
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
    let mut out: Vec<Expr> = interval_roots::roots_of(&g)?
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
    Some(out)
}

pub(super) fn flatten_add_signed(expr: &Expr, scale: Rat, out: &mut Vec<(Rat, Expr)>) {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .for_each(|x| flatten_add_signed(x, scale.clone(), out)),
        Expr::Mul(xs) => {
            let (mut r, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(c) = eval_const_exp_rat(x, 0) {
                    if let Ok(n) = r.checked_mul(&c) {
                        r = n;
                    } else {
                        out.push((scale, expr.clone()));
                        return;
                    }
                } else if matches!(x, Expr::Add(_)) && add.is_none() {
                    add = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(Expr::Add(items)) = add
                && items.len() <= 6
            {
                for it in items {
                    let mut p = rest.clone();
                    p.push(it.clone());
                    flatten_add_signed(
                        &if p.len() == 1 {
                            p.remove(0)
                        } else {
                            Expr::mul(p)
                        },
                        r.clone(),
                        out,
                    );
                }
                return;
            }
            out.push((scale, expr.clone()));
        }
        _ => out.push((scale, expr.clone())),
    }
}
