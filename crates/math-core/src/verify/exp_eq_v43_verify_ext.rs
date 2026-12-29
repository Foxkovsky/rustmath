//! Extended TCB verification for v4.3.0 exponential equations: symbolic log-target solving.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{
    add_scaled_vec, eval_const_exp_rat, flatten_mul_expr, rat_expr, rat_prime_vec, scale_vec,
    vec_ratio, vec_to_const_rat,
};
use super::super::interval_roots;
use super::{PrimeVec, Slot, affine_expr};

pub(super) fn affine_log_sign(c0: &Rat, c1: &Rat, base: &Rat, t: &QuadSurd) -> Option<Ordering> {
    if c1.is_zero() {
        return Some(c0.cmp(&Rat::zero()));
    }
    if *base <= Rat::one() || t.sign_real().ok()? != Ordering::Greater {
        return None;
    }
    let q = c0.neg_val().checked_div(c1).ok()?;
    let (num, den) = (
        i32::try_from(q.numer().to_i64()?).ok()?,
        u32::try_from(q.denom().to_i64()?).ok()?,
    );
    if num.unsigned_abs() > 8 || den == 0 || den > 4 {
        return None;
    }
    let ord = t
        .checked_pow(den)
        .ok()?
        .cmp_real(&QuadSurd::from_rat(&base.checked_pow(num).ok()?))
        .ok()?;
    Some(if c1.is_positive() { ord } else { ord.reverse() })
}

fn surd_prime_vec(t: &QuadSurd) -> Option<PrimeVec> {
    if t.b().is_zero() {
        return rat_prime_vec(t.a());
    }
    if !t.a().is_zero() || !t.b().is_positive() {
        return None;
    }
    let mut p = rat_prime_vec(t.b())?;
    add_scaled_vec(
        &mut p,
        &rat_prime_vec(&Rat::from_int(t.d().clone()))?,
        &Rat::new(Int::one(), Int::from_i64(2)).ok()?,
    )?;
    Some(p)
}

pub(super) fn solve_t(
    slot: &Slot,
    unit: &PrimeVec,
    t: &QuadSurd,
    delta: &Rat,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if let Some(k) = surd_prime_vec(t).and_then(|pv| vec_ratio(&pv, unit)) {
        return solve_slot_rat(slot, &k.checked_add(delta).ok()?, var);
    }
    let (base, eff_t) = match vec_to_const_rat(unit) {
        Some(b) => (b, t.clone()),
        None => (
            vec_to_const_rat(&scale_vec(unit, &Rat::from_i64(2))?)?,
            t.checked_pow(2).ok()?,
        ),
    };
    let be = rat_expr(&base);
    let log_t = if be == Expr::int(10) {
        Expr::log10(eff_t.to_expr())
    } else {
        Expr::log(eff_t.to_expr(), be)
    };
    let target = affine_expr(delta, &Rat::one(), log_t.clone());
    match slot {
        Slot::Poly(p) if p.degree() == Some(1) => {
            let inv = p.coeff(1).checked_recip().ok()?;
            Some(vec![affine_expr(
                &p.coeff(0).neg_val().checked_mul(&inv).ok()?,
                &inv,
                target,
            )])
        }
        Slot::Poly(p) if p.degree() == Some(2) => solve_t_poly2(p, &base, &eff_t, delta, log_t),
        Slot::Rat(n, d) if n.degree().unwrap_or(0) <= 1 && d.degree() == Some(1) => {
            solve_t_rat(n, d, &base, &eff_t, delta, target)
        }
        Slot::Opaque(Expr::Func(FuncKind::Sqrt, a)) if a.len() == 1 => {
            solve_t_sqrt(&a[0], &base, &eff_t, delta, target, var)
        }
        _ => None,
    }
}

fn solve_t_poly2(
    p: &UniPoly,
    base: &Rat,
    eff_t: &QuadSurd,
    delta: &Rat,
    log_t: Expr,
) -> Option<Vec<Expr>> {
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    let fa = Rat::from_i64(4).checked_mul(&a).ok()?;
    let c0 = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(&fa.checked_mul(&c).ok()?)
        .ok()?
        .checked_add(&fa.checked_mul(delta).ok()?)
        .ok()?;
    let sh = b
        .neg_val()
        .checked_div(&Rat::from_i64(2).checked_mul(&a).ok()?)
        .ok()?;
    match affine_log_sign(&c0, &fa, base, eff_t)? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => Some(vec![rat_expr(&sh)]),
        Ordering::Greater => {
            let fa2 = fa.checked_mul(&a).ok()?;
            let rad = Expr::func(
                FuncKind::Sqrt,
                vec![affine_expr(
                    &c0.checked_div(&fa2).ok()?,
                    &fa.checked_div(&fa2).ok()?,
                    log_t,
                )],
            );
            Some(vec![
                affine_expr(&sh, &Rat::from_i64(-1), rad.clone()),
                affine_expr(&sh, &Rat::one(), rad),
            ])
        }
    }
}

fn solve_t_rat(
    n: &UniPoly,
    d: &UniPoly,
    base: &Rat,
    eff_t: &QuadSurd,
    delta: &Rat,
    target: Expr,
) -> Option<Vec<Expr>> {
    let (p, q, r, s) = (n.coeff(1), n.coeff(0), d.coeff(1), d.coeff(0));
    if affine_log_sign(
        &r.checked_mul(delta).ok()?.checked_sub(&p).ok()?,
        &r,
        base,
        eff_t,
    )? == Ordering::Equal
    {
        return Some(Vec::new());
    }
    let num = if s.is_zero() {
        rat_expr(&q)
    } else {
        affine_expr(&q, &s.neg_val(), target.clone())
    };
    Some(vec![Expr::mul(vec![
        num,
        Expr::pow(affine_expr(&p.neg_val(), &r, target), Expr::int(-1)),
    ])])
}

fn solve_t_sqrt(
    inner: &Expr,
    base: &Rat,
    eff_t: &QuadSurd,
    delta: &Rat,
    target: Expr,
    var: &SymbolId,
) -> Option<Vec<Expr>> {
    if affine_log_sign(delta, &Rat::one(), base, eff_t)? == Ordering::Less {
        return Some(Vec::new());
    }
    let p = UniPoly::from_expr(inner, var).ok()??;
    let inv = (p.degree() == Some(1))
        .then(|| p.coeff(1).checked_recip().ok())
        .flatten()?;
    Some(vec![affine_expr(
        &p.coeff(0).neg_val().checked_mul(&inv).ok()?,
        &inv,
        Expr::pow(target, Expr::int(2)),
    )])
}

fn solve_slot_rat(slot: &Slot, k: &Rat, var: &SymbolId) -> Option<Vec<Expr>> {
    match slot {
        Slot::Poly(p) => Some(
            interval_roots::roots_of(&p.checked_sub(&UniPoly::constant(k.clone())).ok()?)?
                .into_iter()
                .map(|s| s.to_expr())
                .collect(),
        ),
        Slot::Rat(n, d) => Some(
            interval_roots::roots_of(&n.checked_sub(&d.checked_scale(k).ok()?).ok()?)?
                .into_iter()
                .filter(|r| !d.eval_surd(r).is_ok_and(|v| v.is_zero()))
                .map(|s| s.to_expr())
                .collect(),
        ),
        Slot::Opaque(Expr::Func(FuncKind::Sqrt, a)) if a.len() == 1 => {
            if k.is_negative() {
                return Some(Vec::new());
            }
            let p = UniPoly::from_expr(&a[0], var).ok()??;
            Some(
                interval_roots::roots_of(
                    &p.checked_sub(&UniPoly::constant(k.checked_mul(k).ok()?))
                        .ok()?,
                )?
                .into_iter()
                .map(|s| s.to_expr())
                .collect(),
            )
        }
        _ => None,
    }
}

pub(super) fn extract_scaled_pow(
    term: &Expr,
    scale: Rat,
    var: &SymbolId,
) -> Option<(Rat, Option<(Expr, Expr)>)> {
    let (mut fs, mut c, mut pow) = (Vec::new(), scale, None);
    flatten_mul_expr(term, &mut fs);
    for f in fs {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            c = c.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = f
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((*b, *e));
        } else {
            return None;
        }
    }
    Some((c, pow))
}
