//! Independent TCB verifier for non-polynomial algebraic 1-variable optimization:
//! even powers, rational-derivative MVT, and single-sqrt Sturm certificates.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::Expr;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::elementary::split_single_sqrt;
use crate::poly::unipoly::UniPoly;

use super::super::{
    diff, domain_check, exact_eval, interval_roots, rational_eval, sturm, trig_v43_interval_verify,
};
use super::parse::{OptBounds, OptDomain, UnivarOpt};
use super::sturm_cert::{
    poly_nonneg_on, rational_bounds, rational_eq_count, root_count_open, sample_in_open,
};
use super::witness::{eval_matches, point_in_opt_bounds, rat_to_expr};

/// Tries algebraic non-polynomial 1-variable TCB certificates.
pub(super) fn verify_univar_extra(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    verify_even_power_opt(opt, val, witness, arg_pts)
        || verify_rational_deriv_opt(opt, val, witness, arg_pts)
        || verify_single_sqrt_opt(opt, val, witness, arg_pts)
}

/// Verifies `min c * (g(x))^(2k) = 0` (`c > 0`, `k >= 1`) without expanding high powers.
fn verify_even_power_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    if !opt.kind.is_min() || !trig_v43_interval_verify::const_eq(val, &Expr::int(0)) {
        return false;
    }
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let Some((coeff, base, exp)) = peel_pos_even_power(&opt.obj) else {
        return false;
    };
    if !coeff.is_positive() || exp < 2 || exp % 2 != 0 {
        return false;
    }
    let Some(pts) = arg_pts else {
        return true;
    };
    let Some((n, d)) = rational_eval::univariate_fraction(&base, &Expr::int(0), &opt.var) else {
        return false;
    };
    let zero = QuadSurd::from_rat(&Rat::zero());
    pts.iter().all(|p| {
        point_in_opt_bounds(p, bounds) == Some(true) && eval_matches(&opt.obj, &opt.var, p, val)
    }) && rational_eq_count(&n, &d, &zero, bounds) == Some(pts.len())
}

fn peel_pos_even_power(expr: &Expr) -> Option<(Rat, Expr, i64)> {
    match expr {
        Expr::Pow(b, e) => {
            let k = exact_eval::as_int(e)?.to_i64()?;
            Some((Rat::one(), b.as_ref().clone(), k))
        }
        Expr::Mul(xs) => {
            let mut coeff = Rat::one();
            let mut pow_part: Option<(Expr, i64)> = None;
            for x in xs {
                if let Some(r) = exact_eval::constant_rational(x) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if let Expr::Pow(b, e) = x
                    && let Some(k) = exact_eval::as_int(e).and_then(Int::to_i64)
                    && pow_part.is_none()
                {
                    pow_part = Some((b.as_ref().clone(), k));
                } else {
                    return None;
                }
            }
            let (b, k) = pow_part?;
            Some((coeff, b, k))
        }
        _ => None,
    }
}

/// Verifies smooth `f` whose derivative `f'(x)` is a rational function via Sturm sign chart + MVT.
fn verify_rational_deriv_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let Some((lo, hi)) = rational_bounds(bounds) else {
        return false;
    };
    let Ok(df) = diff::differentiate(&opt.obj, &opt.var) else {
        return false;
    };
    let Some((n, d)) = rational_eval::univariate_fraction(&df, &Expr::int(0), &opt.var) else {
        return false;
    };
    if root_count_open(&d, lo.as_ref(), hi.as_ref()) != Some(0) {
        return false;
    }
    let Some(roots) = interval_roots::roots_of(&n) else {
        return false;
    };
    if sturm::real_root_count(&n).ok() != Some(roots.len()) {
        return false;
    }
    let mut crit: Vec<Rat> = Vec::new();
    for rt in roots {
        if !rt.b().is_zero() {
            return false;
        }
        let r = rt.a().clone();
        if lo.as_ref().is_none_or(|a| &r > a) && hi.as_ref().is_none_or(|b| &r < b) {
            crit.push(r);
        }
    }
    crit.sort();
    crit.dedup();
    verify_mvt_pieces(opt, val, bounds, &lo, &hi, &crit, &n, &d, arg_pts)
}

#[allow(clippy::too_many_arguments)]
fn verify_mvt_pieces(
    opt: &UnivarOpt,
    val: &Expr,
    bounds: &OptBounds,
    lo: &Option<Rat>,
    hi: &Option<Rat>,
    crit: &[Rat],
    n: &UniPoly,
    d: &UniPoly,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let pieces = super::sturm_cert::build_piece_intervals(lo, hi, crit);
    let mut opt_pts = Vec::new();
    for (p_lo, p_hi) in &pieces {
        let Some(end_expr) = mvt_piece_best_end(opt, p_lo, p_hi, n, d) else {
            return false;
        };
        let fv = trig_v43_interval_verify::simplify_const(
            &domain_check::substitute_expr(&opt.obj, &opt.var, &end_expr),
            0,
        );
        let Some(ord) = trig_v43_interval_verify::cmp_const_real(&fv, val) else {
            return false;
        };
        if (opt.kind.is_min() && ord == Ordering::Less)
            || (!opt.kind.is_min() && ord == Ordering::Greater)
        {
            return false;
        }
        if ord == Ordering::Equal && !opt_pts.contains(&end_expr) {
            opt_pts.push(end_expr);
        }
    }
    let Some(pts) = arg_pts else {
        return !opt_pts.is_empty();
    };
    pts.len() == opt_pts.len()
        && pts.iter().all(|p| {
            point_in_opt_bounds(p, bounds) == Some(true)
                && opt_pts
                    .iter()
                    .any(|o| trig_v43_interval_verify::const_eq(p, o))
        })
}

fn mvt_piece_best_end(
    opt: &UnivarOpt,
    p_lo: &Option<Rat>,
    p_hi: &Option<Rat>,
    n: &UniPoly,
    d: &UniPoly,
) -> Option<Expr> {
    let s = sample_in_open(p_lo.as_ref(), p_hi.as_ref())?;
    let (nv, dv) = (n.eval_rat(&s).ok()?, d.eval_rat(&s).ok()?);
    if nv.is_zero() || dv.is_zero() {
        return None;
    }
    let increasing = nv.is_positive() == dv.is_positive();
    let end = if opt.kind.is_min() == increasing {
        p_lo.as_ref()?
    } else {
        p_hi.as_ref()?
    };
    Some(rat_to_expr(end))
}

/// Verifies `k * sqrt(A(x)) + B(x)` (`k != 0`, `A, B` polynomials over `Rat`) via Sturm.
fn verify_single_sqrt_opt(
    opt: &UnivarOpt,
    val: &Expr,
    witness: &Expr,
    arg_pts: Option<&[Expr]>,
) -> bool {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return false;
    };
    if point_in_opt_bounds(witness, bounds) != Some(true)
        || !eval_matches(&opt.obj, &opt.var, witness, val)
    {
        return false;
    }
    let Some((k, a_poly, b_poly)) = split_single_sqrt(&opt.obj, &opt.var) else {
        return false;
    };
    if supporting_tangent(opt, &k, &a_poly, &b_poly, witness, val).is_some() {
        return arg_pts.is_none_or(|pts| pts.len() == 1);
    }
    let (Some(v_rat), Some((lo, hi))) =
        (exact_eval::constant_rational(val), rational_bounds(bounds))
    else {
        return false;
    };
    if !poly_nonneg_on(&a_poly, lo.as_ref(), hi.as_ref()) {
        return false;
    }
    let Ok(inv_k) = k.checked_recip() else {
        return false;
    };
    let Ok(rhs) = UniPoly::constant(v_rat)
        .checked_sub(&b_poly)
        .and_then(|p| p.checked_scale(&inv_k))
    else {
        return false;
    };
    let ge_mode = opt.kind.is_min() == k.is_positive();
    let Ok(rhs_sq) = rhs.checked_mul(&rhs) else {
        return false;
    };
    let bound_ok = if ge_mode {
        a_poly
            .checked_sub(&rhs_sq)
            .is_ok_and(|d| poly_nonneg_on(&d, lo.as_ref(), hi.as_ref()))
    } else {
        poly_nonneg_on(&rhs, lo.as_ref(), hi.as_ref())
            && rhs_sq
                .checked_sub(&a_poly)
                .is_ok_and(|d| poly_nonneg_on(&d, lo.as_ref(), hi.as_ref()))
    };
    if !bound_ok {
        return false;
    }
    arg_pts.is_none_or(|pts| verify_single_sqrt_arg_pts(&a_poly, &rhs, &rhs_sq, bounds, pts))
}

fn verify_single_sqrt_arg_pts(
    a_poly: &UniPoly,
    rhs: &UniPoly,
    rhs_sq: &UniPoly,
    bounds: &OptBounds,
    pts: &[Expr],
) -> bool {
    let Ok(eq_poly) = a_poly.checked_sub(rhs_sq) else {
        return false;
    };
    let Some(roots) = interval_roots::roots_of(&eq_poly) else {
        return false;
    };
    if sturm::real_root_count(&eq_poly).ok() != Some(roots.len()) {
        return false;
    }
    let valid: Vec<Expr> = roots
        .into_iter()
        .filter(|r| {
            let e = r.to_expr();
            point_in_opt_bounds(&e, bounds) == Some(true)
                && rhs
                    .eval_surd(r)
                    .ok()
                    .and_then(|v| v.sign_real().ok())
                    .is_some_and(|s| s != Ordering::Less)
        })
        .map(|r| r.to_expr())
        .collect();
    pts.len() == valid.len()
        && pts.iter().all(|p| {
            valid
                .iter()
                .any(|v| trig_v43_interval_verify::const_eq(p, v))
        })
}

/// Strict convexity (or concavity for negative k) proves a unique optimizer.
/// r=v−B(w) has the sign of k and r²=k² A(w). Multiplying f'(w)
/// by 2r gives k² A'(w) + 2r B'(w), also valid for an endpoint test.
fn supporting_tangent(
    opt: &UnivarOpt,
    k: &Rat,
    a: &UniPoly,
    b: &UniPoly,
    w: &Expr,
    v: &Expr,
) -> Option<()> {
    let OptDomain::Interval(bounds) = &opt.domain else {
        return None;
    };
    if k.is_zero()
        || opt.kind.is_min() != k.is_positive()
        || a.degree() != Some(2)
        || !a.coeff(2).is_positive()
        || b.degree().is_some_and(|d| d > 1)
    {
        return None;
    }
    let z = a
        .coeff(2)
        .checked_mul(&a.coeff(0))
        .ok()?
        .checked_mul(&Rat::from_i64(4))
        .ok()?;
    if z <= a.coeff(1).checked_mul(&a.coeff(1)).ok()? {
        return None;
    }
    let x = exact_eval::constant_expr_value(w)?;
    let v = exact_eval::constant_expr_value(v)?;
    let r = v.checked_sub(&b.eval_surd(&x).ok()?).ok()?;
    let k2 = QuadSurd::from_rat(&k.checked_mul(k).ok()?);
    if r.sign_real().ok()? != k.cmp(&Rat::zero())
        || r.checked_mul(&r).ok()? != k2.checked_mul(&a.eval_surd(&x).ok()?).ok()?
    {
        return None;
    }
    let m = QuadSurd::from_rat(&b.coeff(1).checked_mul(&Rat::from_i64(2)).ok()?);
    let s = k2
        .checked_mul(&a.derivative().ok()?.eval_surd(&x).ok()?)
        .ok()?
        .checked_add(&r.checked_mul(&m).ok()?)
        .ok()?;
    let edge = match s.sign_real().ok()? {
        Ordering::Equal => return Some(()),
        Ordering::Greater => bounds.lo.as_ref()?,
        Ordering::Less => bounds.hi.as_ref()?,
    };
    (edge.1 && x == exact_eval::constant_expr_value(&edge.0)?).then_some(())
}
