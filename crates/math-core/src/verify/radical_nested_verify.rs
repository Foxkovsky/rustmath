//! Independent TCB algebraic implication checks for nested square-root equations
//! and fractional-exponent root atom extraction.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::numeric_eval::rat_expr;
use super::radical_imply::{
    collect_diff_terms, flatten_mul, scaled_root_rat, scaled_sqrt_rat, split_frac_pow, sum_expr,
};
use super::solution::difference_expr;
use super::{exact_eval, rational_eval};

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
            let r = exact_eval::constant_rational(exp)?;
            if !r.numer().is_one() {
                return None;
            }
            let d = r.denom().to_i64().filter(|d| (3..=32).contains(d))?;
            Some((d, base.as_ref().clone()))
        }
        _ => None,
    }
}

/// Independently constructs the polynomial consequence `P(x)` for a nested sqrt equation.
pub(super) fn consequence_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    direct_nested_poly(l1, r1)
        .or_else(|| direct_nested_poly(r1, l1))
        .or_else(|| denest_sum_poly(l1, r1))
}

/// Exact `QuadSurd` satisfaction predicate for nested square roots, two cube roots,
/// and fractional power equations.
pub(super) fn satisfies_at_surd(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    direct_nested_satisfies(left, right, var, point)
        .or_else(|| direct_nested_satisfies(right, left, var, point))
        .or_else(|| denest_sum_satisfies(left, right, var, point))
        .or_else(|| two_cbrt_satisfies(left, right, var, point))
        .or_else(|| frac_pow_satisfies(left, right, var, point))
}

fn eval_rat(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    let (numer, denom) = rational_eval::univariate_fraction(expr, &Expr::int(0), var)?;
    let d = denom.eval_surd(point).ok()?;
    if d.is_zero() {
        return None;
    }
    numer.eval_surd(point).ok()?.checked_div(&d).ok()
}

fn direct_nested_parts(side: &Expr, other: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    if contains_any_radical(other) {
        return None;
    }
    let (scale, outer_rad) = scaled_sqrt_rat(side)?;
    let (p, c, q) = split_inner_sqrt(&outer_rad)?;
    if contains_any_radical(&p) || contains_any_radical(&c) || contains_any_radical(&q) {
        return None;
    }
    let sq = scale.checked_mul(&scale).ok()?;
    let (p, c) = if sq.is_one() {
        (p, c)
    } else {
        (scale_expr(&sq, p), scale_expr(&sq, c))
    };
    let r = if scale.is_negative() {
        Expr::mul(vec![Expr::int(-1), other.clone()])
    } else {
        other.clone()
    };
    Some((p, c, q, r))
}

fn direct_nested_poly(side: &Expr, other: &Expr) -> Option<Expr> {
    let (p, c, q, r) = direct_nested_parts(side, other)?;
    let diff = difference_expr(&Expr::pow(r, Expr::int(2)), &p);
    Some(difference_expr(
        &Expr::pow(diff, Expr::int(2)),
        &Expr::mul(vec![Expr::pow(c, Expr::int(2)), q]),
    ))
}

fn direct_nested_satisfies(
    side: &Expr,
    other: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let (p, c, q, r) = direct_nested_parts(side, other)?;
    let (vp, vc, vq, vr) = (
        eval_rat(&p, var, point)?,
        eval_rat(&c, var, point)?,
        eval_rat(&q, var, point)?,
        eval_rat(&r, var, point)?,
    );
    if vq.sign_real().ok()? == Ordering::Less || vr.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    let d = vr.checked_mul(&vr).ok()?.checked_sub(&vp).ok()?;
    let (ds, cs) = (d.sign_real().ok()?, vc.sign_real().ok()?);
    if vq.is_zero() || cs == Ordering::Equal {
        return Some(ds == Ordering::Equal);
    }
    Some(ds == cs && d.checked_mul(&d).ok()? == vc.checked_mul(&vc).ok()?.checked_mul(&vq).ok()?)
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

fn scale_expr(sq: &Rat, expr: Expr) -> Expr {
    if sq.is_one() {
        return expr;
    }
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.into_iter()
                .map(|t| Expr::mul(vec![rat_expr(sq), t]))
                .collect(),
        ),
        other => Expr::mul(vec![rat_expr(sq), other]),
    }
}

type DenestSumParts = (Expr, Vec<(i8, Rat, Rat)>, Rat);

fn parse_denest_sum_parts(l1: &Expr, r1: &Expr) -> Option<DenestSumParts> {
    let mut syms = l1.free_symbols();
    syms.extend(r1.free_symbols());
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let (mut sqrts, mut const_sum) = (Vec::new(), Rat::zero());
    for signed in collect_diff_terms(l1, r1) {
        if let Some(r) = exact_eval::constant_rational(&signed) {
            const_sum = const_sum.checked_add(&r).ok()?;
        } else {
            let (scale, rad) = scaled_sqrt_rat(&signed)?;
            let sign: i8 = if scale.is_negative() { -1 } else { 1 };
            let sq = scale.checked_mul(&scale).ok()?;
            sqrts.push((sign, scale_expr(&sq, rad)));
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
    Some((shared_q?.0, linear_terms, rhs))
}

fn denest_sum_poly(l1: &Expr, r1: &Expr) -> Option<Expr> {
    let (linear, linear_terms, rhs) = parse_denest_sum_parts(l1, r1)?;
    let t_roots = solve_piecewise_abs_t(&linear_terms, &rhs)?;
    if t_roots.is_empty() {
        return Some(Expr::int(1));
    }
    let mut factors = Vec::with_capacity(t_roots.len());
    for t in t_roots {
        let t2 = t.checked_mul(&t).ok()?;
        factors.push(difference_expr(&linear, &rat_expr(&t2)));
    }
    Some(if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    })
}

fn denest_sum_satisfies(l1: &Expr, r1: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<bool> {
    let (linear, terms, rhs) = parse_denest_sum_parts(l1, r1)?;
    let vl = eval_rat(&linear, var, point)?;
    if vl.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    if !vl.b().is_zero() {
        return None;
    }
    let t = QuadSurd::from_sqrt_rat(vl.a()).ok()?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut total = zero.clone();
    for (sign, u, v) in terms {
        let val = QuadSurd::from_rat(&u)
            .checked_mul(&t)
            .ok()?
            .checked_add(&QuadSurd::from_rat(&v))
            .ok()?;
        let abs_v = if val.sign_real().ok()? == Ordering::Less {
            zero.checked_sub(&val).ok()?
        } else {
            val
        };
        let signed = if sign < 0 {
            zero.checked_sub(&abs_v).ok()?
        } else {
            abs_v
        };
        total = total.checked_add(&signed).ok()?;
    }
    Some(total == QuadSurd::from_rat(&rhs))
}

fn two_cbrt_satisfies(l1: &Expr, r1: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<bool> {
    let (mut cbrts, mut rest) = (Vec::new(), Vec::new());
    for signed in collect_diff_terms(l1, r1) {
        if let Some((c, 3, rad)) = scaled_root_rat(&signed)
            && (c.is_one() || c.neg_val().is_one())
        {
            cbrts.push((c.is_negative(), rad));
        } else if contains_any_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    if cbrts.len() != 2 {
        return None;
    }
    let ((n1, r1_rad), (n2, r2_rad)) = (cbrts.remove(0), cbrts.remove(0));
    let zero = QuadSurd::from_rat(&Rat::zero());
    let u = eval_rat(&r1_rad, var, point)?;
    let v = eval_rat(&r2_rad, var, point)?;
    let c = zero
        .checked_sub(&eval_rat(&sum_expr(rest), var, point)?)
        .ok()?;
    let vu = if n1 { zero.checked_sub(&u).ok()? } else { u };
    let vv = if n2 { zero.checked_sub(&v).ok()? } else { v };
    let vw = zero.checked_sub(&c.checked_pow(3).ok()?).ok()?;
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

fn frac_pow_satisfies(l1: &Expr, r1: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<bool> {
    let (base, p, q, rhs) = split_frac_pow(l1, r1)?;
    let vb = eval_rat(&base, var, point)?;
    let vr = eval_rat(&rhs, var, point)?;
    let (sb, sr) = (vb.sign_real().ok()?, vr.sign_real().ok()?);
    if q % 2 == 0 && sb == Ordering::Less {
        return Some(false);
    }
    if (q % 2 == 0 || p % 2 == 0) && sr == Ordering::Less {
        return Some(false);
    }
    if q % 2 != 0 && p % 2 != 0 && sb != sr {
        return Some(false);
    }
    let (pu, qu) = (u32::try_from(p).ok()?, u32::try_from(q).ok()?);
    Some(vb.checked_pow(pu).ok()? == vr.checked_pow(qu).ok()?)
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
    let c_rat = exact_eval::constant_rational(c_e)?;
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
            exact_eval::constant_rational(e).is_some_and(|r| !r.is_integer())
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
