//! Nested square-root equations and fractional-exponent root extraction.
//!
//! Handles two competition families:
//! 1. Direct nested square root: `sqrt(P(x) + c*sqrt(Q(x))) = R(x)` (squaring twice
//!    to `(R^2 - P)^2 - c^2 * Q = 0` with exact `QuadSurd` sign & domain filtering).
//! 2. Denestable nested-radical sums: `s1*sqrt(A1(x) + B1*sqrt(L(x))) +
//!    s2*sqrt(A2(x) + B2*sqrt(L(x))) = k` where substituting `t = sqrt(L(x)) >= 0`
//!    turns each outer radicand into an exact perfect square `(u_i*t + v_i)^2`,
//!    failing closed when any sign branch collapses to an interval identity.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::difference;
use super::m2_radical_filter::eval_rat_surd;
use super::poly_extract::{num_error, rat_expr};
use super::radical_eq_ext::{collect_diff_terms, flatten_mul, scaled_sqrt_flat, sum_expr};

/// Matches either `root(d, base)` or `base^(1/d)` for integer `d in 3..=32`.
pub(super) fn root_atom(f: &Expr) -> Option<(i64, Expr)> {
    match f {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Expr::Int(v) = &args[0] else {
                return None;
            };
            let d = v.to_i64().filter(|d| (3..=32).contains(d))?;
            Some((d, args[1].clone()))
        }
        Expr::Pow(base, exp) => {
            let r = as_rat(exp)?;
            if !r.numer().is_one() {
                return None;
            }
            let d = r.denom().to_i64().filter(|d| (3..=32).contains(d))?;
            Some((d, base.as_ref().clone()))
        }
        _ => None,
    }
}

/// Nested square-root equation shape reduced to an exact polynomial consequence.
pub(super) enum NestedSqrtForm {
    Direct {
        p: Expr,
        c: Expr,
        q: Expr,
        r: Expr,
    },
    DenestSum {
        linear: Expr,
        terms: Vec<(i8, Rat, Rat)>,
        rhs: Rat,
        t_roots: Vec<Rat>,
    },
}

/// Parses either a direct nested sqrt or a two-term denestable nested sqrt sum.
pub(super) fn parse(left: &Expr, right: &Expr) -> Option<NestedSqrtForm> {
    parse_direct_nested(left, right)
        .or_else(|| parse_direct_nested(right, left))
        .or_else(|| parse_denest_sum(left, right))
}

/// Returns the polynomial consequence `P(x)` for a nested radical equation.
pub(super) fn target_polynomial(form: &NestedSqrtForm) -> Result<Option<Expr>, Unsupported> {
    match form {
        NestedSqrtForm::Direct { p, c, q, r } => {
            let diff = difference(&Expr::pow(r.clone(), Expr::int(2)), p);
            Ok(Some(difference(
                &Expr::pow(diff, Expr::int(2)),
                &Expr::mul(vec![Expr::pow(c.clone(), Expr::int(2)), q.clone()]),
            )))
        }
        NestedSqrtForm::DenestSum {
            linear, t_roots, ..
        } => {
            if t_roots.is_empty() {
                return Ok(Some(Expr::int(1)));
            }
            let mut factors = Vec::with_capacity(t_roots.len());
            for t in t_roots {
                let t2 = t.checked_mul(t).map_err(num_error)?;
                factors.push(difference(linear, &rat_expr(&t2)));
            }
            Ok(Some(if factors.len() == 1 {
                factors.remove(0)
            } else {
                Expr::mul(factors)
            }))
        }
    }
}

/// Exact `QuadSurd` satisfaction check for nested radical equations.
pub(super) fn satisfies_surd(
    form: &NestedSqrtForm,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    match form {
        NestedSqrtForm::Direct { p, c, q, r } => check_direct_surd(p, c, q, r, var, point),
        NestedSqrtForm::DenestSum {
            linear, terms, rhs, ..
        } => check_denest_sum_surd(linear, terms, rhs, var, point),
    }
}

fn check_direct_surd(
    p: &Expr,
    c: &Expr,
    q: &Expr,
    r: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let (Some(vp), Some(vc), Some(vq), Some(vr)) = (
        eval_rat_surd(p, var, point)?,
        eval_rat_surd(c, var, point)?,
        eval_rat_surd(q, var, point)?,
        eval_rat_surd(r, var, point)?,
    ) else {
        return Ok(false);
    };
    if vq.sign_real()? == Ordering::Less || vr.sign_real()? == Ordering::Less {
        return Ok(false);
    }
    let d = vr.checked_mul(&vr)?.checked_sub(&vp)?;
    let d_sign = d.sign_real()?;
    let c_sign = vc.sign_real()?;
    if vq.is_zero() || c_sign == Ordering::Equal {
        return Ok(d_sign == Ordering::Equal);
    }
    if d_sign != c_sign {
        return Ok(false);
    }
    Ok(d.checked_mul(&d)? == vc.checked_mul(&vc)?.checked_mul(&vq)?)
}

fn check_denest_sum_surd(
    linear: &Expr,
    terms: &[(i8, Rat, Rat)],
    rhs: &Rat,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let Some(vl) = eval_rat_surd(linear, var, point)? else {
        return Ok(false);
    };
    if vl.sign_real()? == Ordering::Less {
        return Ok(false);
    }
    let Some(t_rat) = exact_surd_sqrt_rat(&vl)? else {
        return Ok(false);
    };
    let mut total = Rat::zero();
    for (sign, u, v) in terms {
        let val = u
            .checked_mul(&t_rat)
            .and_then(|ut| ut.checked_add(v))
            .map_err(num_error)?;
        let abs_val = if val.is_negative() {
            val.neg_val()
        } else {
            val
        };
        let signed = if *sign < 0 {
            abs_val.neg_val()
        } else {
            abs_val
        };
        total = total.checked_add(&signed).map_err(num_error)?;
    }
    Ok(total == *rhs)
}

fn exact_surd_sqrt_rat(val: &QuadSurd) -> Result<Option<Rat>, Unsupported> {
    if !val.b().is_zero() {
        return Ok(None);
    }
    val.a().checked_exact_sqrt().map_err(num_error)
}

fn parse_direct_nested(side: &Expr, other: &Expr) -> Option<NestedSqrtForm> {
    if contains_any_radical(other) {
        return None;
    }
    let (scale, outer_rad) = scaled_sqrt_flat(side)?;
    let (p, c, q) = split_inner_sqrt(&outer_rad)?;
    if contains_any_radical(&p) || contains_any_radical(&c) || contains_any_radical(&q) {
        return None;
    }
    let scale_sq = scale.checked_mul(&scale).ok()?;
    let (p, c) = if scale_sq.is_one() {
        (p, c)
    } else {
        (
            canon(&Expr::mul(vec![rat_expr(&scale_sq), p])).ok()?,
            canon(&Expr::mul(vec![rat_expr(&scale_sq), c])).ok()?,
        )
    };
    let r = if scale.is_negative() {
        canon(&Expr::mul(vec![Expr::int(-1), other.clone()])).ok()?
    } else {
        other.clone()
    };
    Some(NestedSqrtForm::Direct { p, c, q, r })
}

fn split_inner_sqrt(radicand: &Expr) -> Option<(Expr, Expr, Expr)> {
    let terms: &[Expr] = match radicand {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut inner: Option<(Expr, Expr)> = None;
    let mut poly_terms = Vec::new();
    for term in terms {
        if let Some((coeff, q)) = split_prod_sqrt_factor(term) {
            if inner.is_some() {
                return None;
            }
            inner = Some((coeff, q));
        } else if contains_any_radical(term) {
            return None;
        } else {
            poly_terms.push(term.clone());
        }
    }
    let (c, q) = inner?;
    Some((sum_expr(poly_terms), c, q))
}

fn split_prod_sqrt_factor(expr: &Expr) -> Option<(Expr, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut found = None;
    let mut rest = Vec::new();
    for f in factors {
        if let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
            && !args[0].free_symbols().is_empty()
            && !contains_any_radical(&args[0])
        {
            if found.is_some() {
                return None;
            }
            found = Some(args[0].clone());
        } else if contains_any_radical(f) {
            return None;
        } else {
            rest.push(f.clone());
        }
    }
    let coeff = if rest.is_empty() {
        Expr::int(1)
    } else if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    Some((coeff, found?))
}

fn parse_denest_sum(left: &Expr, right: &Expr) -> Option<NestedSqrtForm> {
    let mut syms = left.free_symbols();
    syms.extend(right.free_symbols());
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let (mut sqrts, mut const_sum) = (Vec::new(), Rat::zero());
    for signed in collect_diff_terms(left, right) {
        if let Some(r) = as_rat(&signed).or_else(|| canon(&signed).ok().and_then(|c| as_rat(&c))) {
            const_sum = const_sum.checked_add(&r).ok()?;
        } else {
            let (scale, rad) = scaled_sqrt_flat(&signed)?;
            let sign: i8 = if scale.is_negative() { -1 } else { 1 };
            let sq = scale.checked_mul(&scale).ok()?;
            let scaled_rad = if sq.is_one() {
                rad
            } else {
                canon(&Expr::mul(vec![rat_expr(&sq), rad])).ok()?
            };
            sqrts.push((sign, scaled_rad));
        }
    }
    if sqrts.len() != 2 {
        return None;
    }
    let rhs = const_sum.neg_val();
    let mut shared_q: Option<(Expr, UniPoly)> = None;
    let mut linear_terms = Vec::with_capacity(2);
    for (sign, rad) in sqrts {
        let (p_e, c_e, q_e) = split_inner_sqrt(&rad)?;
        let q_poly = UniPoly::from_expr(&q_e, &var).ok()??;
        if q_poly.degree() != Some(1) {
            return None;
        }
        match &shared_q {
            None => shared_q = Some((q_e.clone(), q_poly.clone())),
            Some((_, prev)) if prev != &q_poly => return None,
            _ => {}
        }
        let (u, v) = perfect_square_in_t(&p_e, &c_e, &q_poly, &var)?;
        linear_terms.push((sign, u, v));
    }
    let (linear, _) = shared_q?;
    let t_roots = solve_piecewise_abs_t(&linear_terms, &rhs)?;
    Some(NestedSqrtForm::DenestSum {
        linear,
        terms: linear_terms,
        rhs,
        t_roots,
    })
}

fn perfect_square_in_t(
    p_e: &Expr,
    c_e: &Expr,
    q_poly: &UniPoly,
    var: &SymbolId,
) -> Option<(Rat, Rat)> {
    let p_poly = UniPoly::from_expr(p_e, var).ok()??;
    if p_poly.degree().unwrap_or(0) > 1 {
        return None;
    }
    let c_rat = as_rat(&canon(c_e).ok()?)?;
    // L(x) = a*x + b = t^2 => x = (t^2 - b) / a.
    let a = q_poly.coeff(1);
    let b = q_poly.coeff(0);
    let p1 = p_poly.coeff(1);
    let p0 = p_poly.coeff(0);
    let quad_t2 = p1.checked_div(&a).ok()?;
    let const_t0 = p0.checked_sub(&quad_t2.checked_mul(&b).ok()?).ok()?;
    if !quad_t2.is_positive() {
        return None;
    }
    let u = quad_t2.checked_exact_sqrt().ok()??;
    let two_u = u.checked_mul(&Rat::from_i64(2)).ok()?;
    let v = c_rat.checked_div(&two_u).ok()?;
    if v.checked_mul(&v).ok()? != const_t0 {
        return None;
    }
    Some((u, v))
}

fn solve_piecewise_abs_t(terms: &[(i8, Rat, Rat)], rhs: &Rat) -> Option<Vec<Rat>> {
    let [(s1, u1, v1), (s2, u2, v2)] = terms else {
        return None;
    };
    let mut roots = Vec::new();
    for eps1 in [-1i8, 1] {
        for eps2 in [-1i8, 1] {
            let m1 = Rat::from_i64(i64::from(*s1 * eps1));
            let m2 = Rat::from_i64(i64::from(*s2 * eps2));
            let coeff_t = m1
                .checked_mul(u1)
                .ok()?
                .checked_add(&m2.checked_mul(u2).ok()?)
                .ok()?;
            let const_part = m1
                .checked_mul(v1)
                .ok()?
                .checked_add(&m2.checked_mul(v2).ok()?)
                .ok()?;
            let target = rhs.checked_sub(&const_part).ok()?;
            if coeff_t.is_zero() {
                if target.is_zero() {
                    match branch_interval_bounds(eps1, u1, v1, eps2, u2, v2)? {
                        BranchSpan::Infinite | BranchSpan::NonEmptyInterval => return None,
                        BranchSpan::Point(pt) => {
                            if !roots.contains(&pt) {
                                roots.push(pt);
                            }
                        }
                        BranchSpan::Empty => {}
                    }
                }
                continue;
            }
            let t = target.checked_div(&coeff_t).ok()?;
            if !t.is_negative() && !roots.contains(&t) {
                roots.push(t);
            }
        }
    }
    Some(roots)
}

enum BranchSpan {
    Empty,
    Point(Rat),
    NonEmptyInterval,
    Infinite,
}

fn branch_interval_bounds(
    eps1: i8,
    u1: &Rat,
    v1: &Rat,
    eps2: i8,
    u2: &Rat,
    v2: &Rat,
) -> Option<BranchSpan> {
    let (mut lo, mut hi): (Rat, Option<Rat>) = (Rat::zero(), None);
    for (eps, u, v) in [(eps1, u1, v1), (eps2, u2, v2)] {
        // eps * (u*t + v) >= 0 with u > 0.
        let cut = v.neg_val().checked_div(u).ok()?;
        if eps > 0 {
            if cut > lo {
                lo = cut;
            }
        } else {
            hi = Some(match hi {
                Some(prev) => prev.min(cut),
                None => cut,
            });
        }
    }
    Some(match hi {
        None => BranchSpan::Infinite,
        Some(h) if lo < h => BranchSpan::NonEmptyInterval,
        Some(h) if lo == h => BranchSpan::Point(lo),
        Some(_) => BranchSpan::Empty,
    })
}

fn contains_any_radical(expr: &Expr) -> bool {
    contains_any_radical_depth(expr, 0)
}

fn contains_any_radical_depth(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, _) => true,
        Expr::Pow(b, e) => {
            as_rat(e).is_some_and(|r| !r.is_integer())
                || contains_any_radical_depth(b, depth + 1)
                || contains_any_radical_depth(e, depth + 1)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().any(|x| contains_any_radical_depth(x, depth + 1))
        }
        Expr::Rel(_, a, b) => {
            contains_any_radical_depth(a, depth + 1) || contains_any_radical_depth(b, depth + 1)
        }
        _ => false,
    }
}
