//! Transcendental and fractional-power 1-variable optimization solvers:
//! monotone log composition, homogeneous exponential substitution, and cube lift.

#![forbid(unsafe_code)]

use crate::poly::exponential::Axis;
use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check_substitute, exact_nth_root_rat};

use super::helpers::{
    UnivarSolve, best_of_candidates, const_rat, eval_clean, poly_roots_in_bounds,
    push_closed_endpoints, rat_to_expr, rational_bounds,
};
use super::parse::{OptBounds, OptDomain, OptKind, UnivarOpt};
use super::trans::exact_int_i64;
use super::univar::{deriv_numerator, solve_rational_opt};

/// Dispatches monotone log, exponential substitution, and cube-root lift solvers.
pub(super) fn solve_univar_trans_ext(opt: &UnivarOpt) -> Option<UnivarSolve> {
    solve_monotone_log(opt)
        .or_else(|| solve_exp_subst(opt))
        .or_else(|| solve_cube_lift(opt))
}

fn solve_monotone_log(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (base, inner) = match &opt.obj {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => (&a[1], &a[0]),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => (&Expr::int(10), &a[0]),
        _ => return None,
    };
    let b_rat = const_rat(base)?;
    if !b_rat.is_positive() || b_rat.is_one() {
        return None;
    }
    let inner_kind = if opt.kind.is_min() != (b_rat < Rat::one()) {
        OptKind::Min
    } else {
        OptKind::Max
    };
    let sub = UnivarOpt {
        kind: inner_kind,
        var: opt.var.clone(),
        domain: OptDomain::Interval(bounds.clone()),
        obj: inner.clone(),
    };
    let solved = solve_rational_opt(&sub)?;
    best_of_candidates(&opt.obj, &opt.var, opt.kind, bounds, &solved.pts)
}

fn solve_exp_subst(opt: &UnivarOpt) -> Option<UnivarSolve> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    if bounds.lo.is_some() || bounds.hi.is_some() {
        return None;
    }
    let Axis {
        base: base_r,
        numerator: n,
        denominator: d,
    } = Axis::read(&opt.obj, &opt.var)?;
    let t_sym = SymbolId::new("t");
    let t_opt = UnivarOpt {
        kind: opt.kind,
        var: t_sym.clone(),
        domain: OptDomain::Interval(OptBounds {
            lo: Some((Expr::int(0), false)),
            hi: None,
        }),
        obj: Expr::mul(vec![
            n.to_expr(&t_sym),
            Expr::pow(d.to_expr(&t_sym), Expr::int(-1)),
        ]),
    };
    let solved = solve_rational_opt(&t_opt)?;
    let x_pts = solved
        .pts
        .into_iter()
        .map(|t_pt| eval_clean(&Expr::func(FuncKind::Log, vec![t_pt, rat_to_expr(&base_r)])))
        .collect();
    Some(UnivarSolve {
        val: solved.val,
        pts: x_pts,
        periodic: None,
    })
}

/// Solves positive cube-root functions on `x >= lo > 0` by lifting `f(x)^3` to `Q(x)`.
fn solve_cube_lift(opt: &UnivarOpt) -> Option<UnivarSolve> {
    if opt.kind.is_arg() {
        return None;
    }
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    let (lo, _) = rational_bounds(bounds)?;
    if !lo.as_ref().is_some_and(Rat::is_positive) {
        return None;
    }
    let u = SymbolId::new("__u_cube");
    let sub_u = domain_check_substitute(
        &opt.obj,
        &opt.var,
        &Expr::pow(Expr::Symbol(u.clone()), Expr::int(3)),
    );
    let form = extract_rational(&simplify_u_cube_strip_abs(&sub_u, &u)?, &u).ok()??;
    let ((pr, pa), (qr, qa)) = (factor_u_cube(&form.numer)?, factor_u_cube(&form.denom)?);
    let (p3, q3) = (cube_poly(&pa)?, cube_poly(&qa)?);
    let shift = pr as i64 - qr as i64;
    let (na, da) = if shift >= 0 {
        (shift_poly(&p3, shift as usize)?, q3)
    } else {
        (p3, shift_poly(&q3, (-shift) as usize)?)
    };
    let mut cands = poly_roots_in_bounds(&deriv_numerator(&na, &da)?, bounds)?;
    push_closed_endpoints(bounds, &mut cands);
    let lifted_obj = Expr::mul(vec![
        na.to_expr(&opt.var),
        Expr::pow(da.to_expr(&opt.var), Expr::int(-1)),
    ]);
    let best = best_of_candidates(&lifted_obj, &opt.var, opt.kind, bounds, &cands)?;
    let val_rat = const_rat(&best.val)?;
    let val = exact_nth_root_rat(&val_rat, 3)
        .map(|rt| rat_to_expr(&rt))
        .unwrap_or_else(|| simplify_cube_root_rat(&val_rat));
    Some(UnivarSolve {
        val: eval_clean(&val),
        pts: best.pts,
        periodic: None,
    })
}

fn simplify_cube_root_rat(r: &Rat) -> Expr {
    let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) else {
        return Expr::func(FuncKind::Root, vec![Expr::int(3), rat_to_expr(r)]);
    };
    if n <= 0 || d <= 0 {
        return Expr::func(FuncKind::Root, vec![Expr::int(3), rat_to_expr(r)]);
    }
    let (out_n, rem_n) = split_cube_part(n);
    let (out_d, rem_d) = split_cube_part(d);
    match (
        Rat::new(Int::from_i64(out_n), Int::from_i64(out_d)).ok(),
        Rat::new(Int::from_i64(rem_n), Int::from_i64(rem_d)).ok(),
    ) {
        (Some(c), Some(rd)) => Expr::mul(vec![
            rat_to_expr(&c),
            Expr::func(FuncKind::Root, vec![Expr::int(3), rat_to_expr(&rd)]),
        ]),
        _ => Expr::func(FuncKind::Root, vec![Expr::int(3), rat_to_expr(r)]),
    }
}

fn split_cube_part(mut n: i64) -> (i64, i64) {
    let (mut out, mut p) = (1i64, 2i64);
    while p * p * p <= n {
        while n % (p * p * p) == 0 {
            out *= p;
            n /= p * p * p;
        }
        p += 1;
    }
    (out, n)
}

fn simplify_u_cube_strip_abs(expr: &Expr, u: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            let inner = simplify_u_cube_strip_abs(&a[0], u)?;
            let at_one = const_rat(&domain_check_substitute(&inner, u, &Expr::int(1)))?;
            match at_one.cmp(&Rat::zero()) {
                Ordering::Greater => Some(inner),
                Ordering::Less => Some(Expr::mul(vec![Expr::int(-1), inner])),
                Ordering::Equal => None,
            }
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let deg = exact_int_i64(&a[0])?;
            let inner = simplify_u_cube_strip_abs(&a[1], u)?;
            let exp = u_monomial_exp(&inner, u)?;
            (deg > 0 && exp % deg == 0)
                .then(|| Expr::pow(Expr::Symbol(u.clone()), Expr::int(exp / deg)))
        }
        Expr::Pow(b, e) => {
            let base = simplify_u_cube_strip_abs(b, u)?;
            if let Some(r) = const_rat(e)
                && !r.is_integer()
                && let Some(k) = u_monomial_exp(&base, u)
                && let Ok(prod) = r.checked_mul(&Rat::from_i64(k))
                && prod.is_integer()
            {
                return Some(Expr::pow(Expr::Symbol(u.clone()), Expr::Int(prod.numer())));
            }
            Some(Expr::pow(base, e.as_ref().clone()))
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| simplify_u_cube_strip_abs(x, u))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| simplify_u_cube_strip_abs(x, u))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        other => Some(other.clone()),
    }
}

fn u_monomial_exp(expr: &Expr, u: &SymbolId) -> Option<i64> {
    match expr {
        Expr::Symbol(s) if s == u => Some(1),
        Expr::Pow(b, e) => u_monomial_exp(b, u)?.checked_mul(exact_int_i64(e)?),
        _ => None,
    }
}

fn factor_u_cube(p: &UniPoly) -> Option<(usize, UniPoly)> {
    let mut rem_mod: Option<usize> = None;
    for (deg, c) in p.coeffs().iter().enumerate() {
        if !c.is_zero() {
            let m = deg % 3;
            match rem_mod {
                None => rem_mod = Some(m),
                Some(prev) if prev != m => return None,
                Some(_) => {}
            }
        }
    }
    let r = rem_mod.unwrap_or(0);
    let max_a = p.coeffs().len().saturating_sub(1).saturating_sub(r) / 3;
    let mut coeffs = vec![Rat::zero(); max_a + 1];
    for (deg, c) in p.coeffs().iter().enumerate() {
        if !c.is_zero() {
            coeffs[(deg - r) / 3] = c.clone();
        }
    }
    Some((r, UniPoly::from_coeffs(coeffs).ok()?))
}

fn cube_poly(p: &UniPoly) -> Option<UniPoly> {
    p.checked_mul(p).ok()?.checked_mul(p).ok()
}

fn shift_poly(p: &UniPoly, shift: usize) -> Option<UniPoly> {
    let mut coeffs = vec![Rat::zero(); shift];
    coeffs.extend(p.coeffs().iter().cloned());
    UniPoly::from_coeffs(coeffs).ok()
}
