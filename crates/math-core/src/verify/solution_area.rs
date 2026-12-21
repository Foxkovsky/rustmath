//! Exact area and calculus answer cross-checks used by the solution audit.

use std::cmp::Ordering;

use super::calc_support::IntegralParts;
use super::calc_verify::primitive;
use super::{domain_check, eval, interval_roots, sturm, trig_equiv};
use crate::ast::{Answer, Confidence, Expr, FuncKind, Obligation, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

pub(super) fn calc_answer(
    obligation: &Obligation,
    answer: &Answer,
    after: &Expr,
) -> Option<VerifyFailure> {
    match (obligation, answer) {
        (
            Obligation::AntiderivativeCheck | Obligation::AntiderivativeBackSubst { .. },
            Answer::Antiderivative {
                expr,
                var,
                constant,
            },
        ) if constant != var
            && !expr.free_symbols().contains(constant)
            && trig_equiv::equivalent(expr, after) =>
        {
            None
        }
        (
            Obligation::DerivativeCheck
            | Obligation::ImplicitDerivCheck
            | Obligation::GradientCheck
            | Obligation::TaylorCheck
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck,
            Answer::Expr(value),
        ) if value == after || trig_equiv::equivalent(value, after) => None,
        (Obligation::LimitCheck | Obligation::DefiniteIntegralCheck, Answer::Diverges { .. }) => {
            None
        }
        (Obligation::AntiderivativeCheck | Obligation::AntiderivativeBackSubst { .. }, _) => {
            Some(VerifyFailure::AntiderivativeMismatch)
        }
        (Obligation::DerivativeCheck, _) => Some(VerifyFailure::DerivativeMismatch),
        (Obligation::LimitCheck, _) => Some(VerifyFailure::LimitMismatch),
        (Obligation::DefiniteIntegralCheck, _) => Some(VerifyFailure::DefiniteIntegralMismatch),
        _ => Some(VerifyFailure::AreaPartitionIncomplete),
    }
}
#[path = "solution_area_ext.rs"]
mod ext;

pub(crate) use ext::{affine_radical_area, area_bound, improper_nonneg};

pub(crate) fn exact_area(parts: &IntegralParts, claimed: &Expr, step: &Step) -> Option<bool> {
    if let Some(inner) = unwrap_abs_power(&parts.body) {
        if let Some(matched) = exact_abs_definite(parts, claimed) {
            return Some(matched);
        }
        let poly = UniPoly::from_expr(&inner, &parts.var).ok().flatten()?;
        let prim = poly_antiderivative(&poly)?;
        return exact_poly_area(&poly, &prim.to_expr(&parts.var), parts, claimed);
    }
    let (f, Confidence::Proved) = primitive(parts, step)? else {
        return None;
    };
    if let Ok(Some(poly)) = UniPoly::from_expr(&parts.body, &parts.var) {
        return exact_poly_area(&poly, &f, parts, claimed);
    }
    if let Some(matched) = ext::exact_ln_area(parts, &f, claimed) {
        return Some(matched);
    }
    exact_nonpoly_area(parts, &f, claimed)
}

fn exact_nonpoly_area(parts: &IntegralParts, f: &Expr, claimed: &Expr) -> Option<bool> {
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    if start.cmp_real(&end).ok()? == Ordering::Greater {
        std::mem::swap(&mut start, &mut end);
    }
    let interior = nonpoly_interior_roots(&parts.body, &parts.var, &start, &end)?;
    let mut points = vec![start];
    points.extend(interior);
    points.push(end);
    let half = QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?);
    let mut pieces = Vec::new();
    for pair in points.windows(2) {
        let mid = pair[0]
            .checked_add(&pair[1])
            .ok()?
            .checked_mul(&half)
            .ok()?;
        let sign = eval_body_sign(&parts.body, &parts.var, &mid)?;
        if sign == Ordering::Equal {
            continue;
        }
        let f_hi = domain_check::substitute_expr(f, &parts.var, &pair[1].to_expr());
        let f_lo = domain_check::substitute_expr(f, &parts.var, &pair[0].to_expr());
        let diff = Expr::add(vec![f_hi, Expr::mul(vec![Expr::int(-1), f_lo])]);
        pieces.push(if sign == Ordering::Greater {
            diff
        } else {
            Expr::mul(vec![Expr::int(-1), diff])
        });
    }
    let total = match pieces.len() {
        0 => Expr::int(0),
        1 => pieces.remove(0),
        _ => Expr::add(pieces),
    };
    Some(
        eval::eval_diff_is_zero(&total, claimed)
            || trig_equiv::equivalent(&total, claimed)
            || super::log_normal::identity_under(&total, claimed, &crate::ast::Domain::real()),
    )
}

fn nonpoly_interior_roots(
    body: &Expr,
    var: &SymbolId,
    start: &QuadSurd,
    end: &QuadSurd,
) -> Option<Vec<QuadSurd>> {
    if is_sign_constant_exp(body, var) {
        return Some(Vec::new());
    }
    if let Some((numer, denom)) =
        super::rational_eval::univariate_fraction(body, &Expr::int(0), var)
        && denom.degree().is_some_and(|d| d >= 1)
    {
        let d_roots = complete_poly_roots(&denom)?;
        if d_roots.iter().any(|r| {
            r.cmp_real(start).ok() != Some(Ordering::Less)
                && r.cmp_real(end).ok() != Some(Ordering::Greater)
        }) {
            return None;
        }
        let n_roots = complete_poly_roots(&numer)?;
        return Some(
            n_roots
                .into_iter()
                .filter(|r| inside(r, start, end))
                .collect(),
        );
    }
    if start.sign_real().ok()? != Ordering::Less {
        let t_var = SymbolId::new("__ver_root_t");
        for deg in [2u32, 3u32] {
            let Some(sub) = ext::sub_root_var(body, var, &t_var, deg) else {
                continue;
            };
            let Some(poly) = UniPoly::from_expr(&sub, &t_var).ok().flatten() else {
                continue;
            };
            let Some(t_roots) = complete_poly_roots(&poly) else {
                continue;
            };
            let mut x_roots = Vec::new();
            for tr in t_roots {
                if tr.sign_real().ok()? == Ordering::Greater {
                    let mut pw = tr.clone();
                    for _ in 1..deg {
                        pw = pw.checked_mul(&tr).ok()?;
                    }
                    if inside(&pw, start, end) {
                        x_roots.push(pw);
                    }
                }
            }
            x_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
            x_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
            return Some(x_roots);
        }
    }
    None
}

fn complete_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    let mut roots = interval_roots::roots_of(poly)?;
    roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    (sturm::real_root_count(poly).ok()? == roots.len()).then_some(roots)
}

fn eval_body_sign(body: &Expr, var: &SymbolId, pt: &QuadSurd) -> Option<Ordering> {
    if let Some(v) = super::exact_eval::eval_at_point(body, var, pt) {
        return v.sign_real().ok();
    }
    let sub = domain_check::substitute_expr(body, var, &pt.to_expr());
    if super::rat_interval::is_interval_positive(&sub) {
        return Some(Ordering::Greater);
    }
    if super::rat_interval::is_interval_negative(&sub) {
        return Some(Ordering::Less);
    }
    None
}

fn is_sign_constant_exp(expr: &Expr, var: &SymbolId) -> bool {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut saw_exp = false;
    for f in factors {
        if !f.free_symbols().contains(var) {
            if super::exact_eval::constant_expr_value(f).is_some_and(|v| v.is_zero()) {
                return false;
            }
            continue;
        }
        if let Expr::Pow(b, e) = f
            && (matches!(b.as_ref(), Expr::Const(crate::ast::MathConst::E))
                || super::exact_eval::constant_rational(b).is_some_and(|r| r.is_positive()))
            && UniPoly::from_expr(e, var).ok().flatten().is_some()
        {
            saw_exp = true;
        } else {
            return false;
        }
    }
    saw_exp
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul(i, out)),
        other => out.push(other),
    }
}
fn exact_poly_area(
    poly: &UniPoly,
    f: &Expr,
    parts: &IntegralParts,
    claimed: &Expr,
) -> Option<bool> {
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    if start.cmp_real(&end).ok()? == Ordering::Greater {
        std::mem::swap(&mut start, &mut end);
    }
    let mut all_roots = interval_roots::roots_of(poly)?;
    all_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    all_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    if sturm::real_root_count(poly).ok()? != all_roots.len() {
        return None;
    }
    let mut points = vec![start.clone()];
    points.extend(all_roots.into_iter().filter(|r| inside(r, &start, &end)));
    points.push(end);
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        total = total
            .checked_add(&area_piece(f, &parts.var, &pair[0], &pair[1])?)
            .ok()?;
    }
    Some(eval::eval_diff_is_zero(&total.to_expr(), claimed))
}
fn inside(value: &QuadSurd, start: &QuadSurd, end: &QuadSurd) -> bool {
    value.cmp_real(start).ok() == Some(Ordering::Greater)
        && value.cmp_real(end).ok() == Some(Ordering::Less)
}
fn quad_bound(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(expr).ok().flatten()
}
fn area_piece(f: &Expr, var: &SymbolId, start: &QuadSurd, end: &QuadSurd) -> Option<QuadSurd> {
    let piece = primitive_at(f, var, end)?
        .checked_sub(&primitive_at(f, var, start)?)
        .ok()?;
    if piece.sign_real().ok() != Some(Ordering::Less) {
        return Some(piece);
    }
    piece
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()
}
fn primitive_at(f: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    eval::constant_value(&domain_check::substitute_expr(f, var, &point.to_expr()))
}

/// Independent exact check for `∫_a^b (rest(x) + c * |p(x)|) dx` over quadratic surds.
pub(crate) fn exact_abs_definite(parts: &IntegralParts, claimed: &Expr) -> Option<bool> {
    let (rest, coeff, abs_poly) = split_abs_poly(&parts.body, &parts.var)?;
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    let flip = start.cmp_real(&end).ok()? == Ordering::Greater;
    if flip {
        std::mem::swap(&mut start, &mut end);
    }
    let mut all_roots = interval_roots::roots_of(&abs_poly)?;
    all_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    all_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    if sturm::real_root_count(&abs_poly).ok()? != all_roots.len() {
        return None;
    }
    let mut points = vec![start.clone()];
    points.extend(all_roots.into_iter().filter(|r| inside(r, &start, &end)));
    points.push(end);
    let half = QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?);
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        let mid = pair[0]
            .checked_add(&pair[1])
            .ok()?
            .checked_mul(&half)
            .ok()?;
        let sign = if abs_poly.eval_surd(&mid).ok()?.sign_real().ok()? == Ordering::Less {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
        let scale = coeff.checked_mul(&sign).ok()?;
        let piece = rest
            .checked_add(&abs_poly.checked_scale(&scale).ok()?)
            .ok()?;
        let prim = poly_antiderivative(&piece)?;
        let val = prim
            .eval_surd(&pair[1])
            .ok()?
            .checked_sub(&prim.eval_surd(&pair[0]).ok()?)
            .ok()?;
        total = total.checked_add(&val).ok()?;
    }
    if flip {
        total = total
            .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?;
    }
    Some(eval::eval_diff_is_zero(&total.to_expr(), claimed))
}

fn split_abs_poly(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, Rat, UniPoly)> {
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut rest_terms = Vec::new();
    let mut found: Option<(Rat, UniPoly)> = None;
    for item in items {
        if let Some((c, inner)) = scaled_abs_term(item) {
            let poly = UniPoly::from_expr(inner, var).ok().flatten()?;
            if poly.degree().is_none_or(|d| d == 0 || d > 6) {
                return None;
            }
            match &mut found {
                None => found = Some((c, poly)),
                Some((prev_c, prev_p)) if *prev_p == poly => {
                    *prev_c = prev_c.checked_add(&c).ok()?;
                }
                _ => return None,
            }
        } else {
            rest_terms.push(item.clone());
        }
    }
    let (coeff, abs_poly) = found?;
    if coeff.is_zero() {
        return None;
    }
    let rest_poly = if rest_terms.is_empty() {
        UniPoly::zero()
    } else {
        let rest_expr = if rest_terms.len() == 1 {
            rest_terms.remove(0)
        } else {
            Expr::add(rest_terms)
        };
        UniPoly::from_expr(&rest_expr, var).ok().flatten()?
    };
    Some((rest_poly, coeff, abs_poly))
}

fn scaled_abs_term(expr: &Expr) -> Option<(Rat, &Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr {
        return (args.len() == 1).then(|| (Rat::one(), &args[0]));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut inner = None;
    for item in items {
        if let Some(r) = super::exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Abs, args) = item
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(&args[0]);
        } else {
            return None;
        }
    }
    Some((coeff, inner?))
}

fn unwrap_abs_power(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => Some(a[0].clone()),
        Expr::Pow(b, e) if matches!(e.as_ref(), Expr::Int(k) if k.is_positive()) => {
            if let Expr::Func(FuncKind::Abs, a) = b.as_ref()
                && a.len() == 1
            {
                Some(Expr::pow(a[0].clone(), e.as_ref().clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn poly_antiderivative(poly: &UniPoly) -> Option<UniPoly> {
    let Some(deg) = poly.degree() else {
        return Some(UniPoly::zero());
    };
    let mut coeffs = vec![Rat::zero(); deg + 2];
    for (k, slot) in coeffs.iter_mut().enumerate().skip(1) {
        let c = poly.coeff(k - 1);
        if !c.is_zero() {
            let denom = Rat::from_i64(i64::try_from(k).ok()?);
            *slot = c.checked_div(&denom).ok()?;
        }
    }
    UniPoly::from_coeffs(coeffs).ok()
}
