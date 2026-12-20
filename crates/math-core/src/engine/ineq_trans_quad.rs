//! Quadratic-in-`b^(m*x)` exponential inequality solver (including shifted and negative degrees).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Expr, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{finish, holds, relation, roots_of, sorted_roots};
use super::ineq_trans::base_order;
use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};
use super::transcendental_eq::{is_valid_base, log_target};

/// Solves quadratic-in-`b^(m*x)` inequalities (`A*(b^(m*x))^2 + B*b^(m*x) + C op 0`).
pub(super) fn quad_exp_ineq(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let Some((base, slope, poly)) = extract_quad_exp_poly(left, right, var)? else {
        return Ok(None);
    };
    let mut pos_roots: Vec<QuadSurd> = roots_of(&poly)?
        .into_iter()
        .filter(|r| r.sign_real().ok() == Some(Ordering::Greater))
        .collect();
    pos_roots = sorted_roots(pos_roots)?;
    let increasing = base_order(&base)? == Some(Ordering::Greater);
    let monotone_inc = increasing == slope.is_positive();
    let t_intervals = positive_t_intervals(&poly, op, &pos_roots)?;
    let mut x_intervals = Vec::new();
    for (t_lo, t_lo_closed, t_hi, t_hi_closed) in t_intervals {
        let map_t = |t: &QuadSurd| -> Result<Expr, Unsupported> {
            let log_t = canon(&log_target(&t.to_expr(), &base))?;
            let inv_m = Rat::one().checked_div(&slope).map_err(num_error)?;
            canon(&Expr::mul(vec![rat_expr(&inv_m), log_t]))
        };
        let (lo_b, hi_b) = if monotone_inc {
            (
                bound_from(t_lo.as_ref(), t_lo_closed, true, &map_t)?,
                bound_from(t_hi.as_ref(), t_hi_closed, false, &map_t)?,
            )
        } else {
            (
                bound_from(t_hi.as_ref(), t_hi_closed, true, &map_t)?,
                bound_from(t_lo.as_ref(), t_lo_closed, false, &map_t)?,
            )
        };
        x_intervals.push(Interval::new(lo_b, hi_b)?);
    }
    if !monotone_inc {
        x_intervals.reverse();
    }
    let mut result = finish(current, var, x_intervals, Vec::new())?;
    if let Some(surd_roots) = mapped_roots(&pos_roots, &base, &slope)? {
        let points = super::m2_sign_chart::points_of(surd_roots);
        return super::m2_sign_chart::attach(result, problem, var, op, points, &[]);
    }
    if poly.degree() == Some(2)
        && let Some(out) = &mut result
    {
        let [c, b, a] = [0, 1, 2].map(|i| rat_expr(&poly.coeff(i)));
        let discriminant = Expr::add(vec![
            Expr::pow(b, Expr::int(2)),
            Expr::mul(vec![Expr::int(-4), a, c]),
        ]);
        let value = canon(&discriminant)?;
        out.step.detail = Some(super::m4_complex_steps::calculation_chain(vec![
            discriminant,
            value,
        ]));
    }
    Ok(result)
}

fn mapped_roots(
    roots: &[QuadSurd],
    base: &Expr,
    slope: &Rat,
) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    let mut values = Vec::new();
    for root in roots {
        let log_t = canon(&log_target(&root.to_expr(), base))?;
        let inv_m = Rat::one().checked_div(slope).map_err(num_error)?;
        let x_expr = canon(&Expr::mul(vec![rat_expr(&inv_m), log_t]))?;
        let Some(surd) = QuadSurd::try_from_expr(&x_expr)? else {
            return Ok(None);
        };
        values.push(surd);
    }
    Ok(Some(values))
}

fn bound_from<F: Fn(&QuadSurd) -> Result<Expr, Unsupported>>(
    val: Option<&QuadSurd>,
    closed: bool,
    is_lower: bool,
    map: &F,
) -> Result<Bound, Unsupported> {
    match val {
        None if is_lower => Ok(Bound::neg_inf()),
        None => Ok(Bound::pos_inf()),
        Some(t) if closed => Ok(Bound::closed(map(t)?)),
        Some(t) => Ok(Bound::open(map(t)?)),
    }
}

type TSpan = (Option<QuadSurd>, bool, Option<QuadSurd>, bool);

fn positive_t_intervals(
    poly: &UniPoly,
    op: RelOp,
    pos_roots: &[QuadSurd],
) -> Result<Vec<TSpan>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let mut cells: Vec<(Option<QuadSurd>, Option<QuadSurd>, QuadSurd)> = Vec::new();
    if let Some(first) = pos_roots.first() {
        cells.push((None, Some(first.clone()), first.checked_div(&two)?));
        for pair in pos_roots.windows(2) {
            cells.push((
                Some(pair[0].clone()),
                Some(pair[1].clone()),
                super::ineq_extra::sample_between(&pair[0], &pair[1])?,
            ));
        }
        if let Some(last) = pos_roots.last() {
            cells.push((Some(last.clone()), None, last.checked_add(&one)?));
        }
    } else {
        cells.push((None, None, one));
    }
    let mut out: Vec<(Option<QuadSurd>, bool, Option<QuadSurd>, bool)> = Vec::new();
    let eq_holds = matches!(op, RelOp::Le | RelOp::Ge);
    for (lo, hi, sample) in cells {
        if holds(op, poly.eval_surd(&sample)?.sign_real()?) {
            let lo_c = lo.is_some() && eq_holds;
            let hi_c = hi.is_some() && eq_holds;
            if let Some(prev) = out.last_mut()
                && prev.2 == lo
                && prev.3
                && lo_c
            {
                prev.2 = hi;
                prev.3 = hi_c;
            } else {
                out.push((lo, lo_c, hi, hi_c));
            }
        }
    }
    Ok(out)
}

fn extract_quad_exp_poly(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Rat, UniPoly)>, Unsupported> {
    let mut signed = Vec::new();
    flatten_signed(left, 1, &mut signed);
    flatten_signed(right, -1, &mut signed);
    let mut raw_bases = Vec::new();
    for (_, term) in &signed {
        collect_exp_bases(term, var, &mut raw_bases);
    }
    if raw_bases.is_empty() {
        return Ok(None);
    }
    raw_bases.sort();
    for candidate in &raw_bases {
        if let Some(found) = try_quad_exp_base(&signed, candidate, var)? {
            return Ok(Some(found));
        }
    }
    try_two_base_homogeneous(&signed, var)
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}

fn collect_exp_bases(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(b, e) if is_valid_base(b) && e.free_symbols().contains(var) => {
            if !out.contains(b.as_ref()) {
                out.push(b.as_ref().clone());
            }
            if let Some(root) = base_prime_root(b)
                && !out.contains(&root)
            {
                out.push(root);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_exp_bases(item, var, out);
            }
        }
        _ => {}
    }
}

fn base_prime_root(base: &Expr) -> Option<Expr> {
    let r = crate::canon::eval::as_rat(&canon(base).ok()?)?;
    if !r.is_positive() || r.is_one() {
        return None;
    }
    let gt_one = if r > Rat::one() {
        r
    } else {
        Rat::one().checked_div(&r).ok()?
    };
    let n = gt_one
        .is_integer()
        .then(|| gt_one.numer().to_i64())
        .flatten()?;
    for g in 2..=32_i64 {
        let mut acc = g;
        for _ in 2..=12 {
            acc = acc.checked_mul(g)?;
            if acc == n {
                return Some(Expr::int(g));
            }
            if acc > n {
                break;
            }
        }
    }
    None
}

fn try_quad_exp_base(
    terms: &[(i8, &Expr)],
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Rat, UniPoly)>, Unsupported> {
    let mut parsed: Vec<(Rat, Rat)> = Vec::new();
    let mut const_term = Rat::zero();
    for &(sign, raw_term) in terms {
        let term = canon(raw_term)?;
        if let Some(r) = crate::canon::eval::as_rat(&term) {
            let s = if sign < 0 { r.neg_val() } else { r };
            const_term = const_term.checked_add(&s).map_err(num_error)?;
            continue;
        }
        let Some((coeff, slope)) = parse_exp_term(&term, candidate, var)? else {
            return Ok(None);
        };
        let s = if sign < 0 { coeff.neg_val() } else { coeff };
        parsed.push((s, slope));
    }
    let Some(unit) = parsed
        .iter()
        .map(|(_, s)| {
            if s.is_negative() {
                s.neg_val()
            } else {
                s.clone()
            }
        })
        .filter(|s| !s.is_zero())
        .min()
    else {
        return Ok(None);
    };
    let (mut c_neg, mut c_zero, mut c_one, mut c_two) =
        (Rat::zero(), const_term, Rat::zero(), Rat::zero());
    for (coeff, slope) in parsed {
        let ratio = slope.checked_div(&unit).map_err(num_error)?;
        let Some(deg) = ratio.is_integer().then(|| ratio.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        match deg {
            -1 => c_neg = c_neg.checked_add(&coeff).map_err(num_error)?,
            0 => c_zero = c_zero.checked_add(&coeff).map_err(num_error)?,
            1 => c_one = c_one.checked_add(&coeff).map_err(num_error)?,
            2 => c_two = c_two.checked_add(&coeff).map_err(num_error)?,
            _ => return Ok(None),
        }
    }
    let coeffs = if !c_neg.is_zero() {
        if !c_two.is_zero() {
            return Ok(None);
        }
        vec![c_neg, c_zero, c_one]
    } else if !c_two.is_zero() {
        vec![c_zero, c_one, c_two]
    } else if !c_one.is_zero() {
        vec![c_zero, c_one]
    } else {
        return Ok(None);
    };
    let poly = UniPoly::from_coeffs(coeffs)?;
    Ok(matches!(poly.degree(), Some(1 | 2)).then_some((candidate.clone(), unit, poly)))
}

fn try_two_base_homogeneous(
    terms: &[(i8, &Expr)],
    var: &SymbolId,
) -> Result<Option<(Expr, Rat, UniPoly)>, Unsupported> {
    let mut groups: Vec<(Rat, Rat)> = Vec::new();
    let mut common_slope: Option<Rat> = None;
    for &(sign, raw_term) in terms {
        let term = canon(raw_term)?;
        if matches!(term, Expr::Int(ref v) if v.is_zero()) {
            continue;
        }
        let Some((base_r, coeff, slope)) = parse_own_base_exp(&term, var)? else {
            return Ok(None);
        };
        if let Some(ref s) = common_slope {
            if *s != slope {
                return Ok(None);
            }
        } else {
            common_slope = Some(slope);
        }
        let sc = if sign < 0 { coeff.neg_val() } else { coeff };
        if let Some(entry) = groups.iter_mut().find(|(b, _)| *b == base_r) {
            entry.1 = entry.1.checked_add(&sc).map_err(num_error)?;
        } else {
            groups.push((base_r, sc));
        }
    }
    groups.retain(|(_, c)| !c.is_zero());
    let (Some(slope), [(b1, c1), (b2, c2)]) = (common_slope, groups.as_slice()) else {
        return Ok(None);
    };
    let ratio_base = b1.checked_div(b2).map_err(num_error)?;
    if !ratio_base.is_positive() || ratio_base.is_one() {
        return Ok(None);
    }
    let poly = UniPoly::from_coeffs(vec![c2.clone(), c1.clone()])?;
    Ok(Some((rat_expr(&ratio_base), slope, poly)))
}

fn parse_own_base_exp(term: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat, Rat)>, Unsupported> {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut found_pow) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            coeff = coeff.checked_mul(&r).map_err(num_error)?;
        } else if let Expr::Pow(b, e) = f
            && is_valid_base(b)
            && e.free_symbols().contains(var)
            && found_pow.is_none()
        {
            found_pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return Ok(None);
        }
    }
    let Some((base, exp)) = found_pow else {
        return Ok(None);
    };
    let Some(base_r) = crate::canon::eval::as_rat(&canon(base)?) else {
        return Ok(None);
    };
    let Some(poly) = UniPoly::from_expr(exp, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(1) {
        return Ok(None);
    }
    let slope = poly.coeff(1);
    let shift = poly.coeff(0);
    if !shift.is_zero() {
        let Some(si) = shift.is_integer().then(|| shift.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        let Some(si32) = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16) else {
            return Ok(None);
        };
        coeff = coeff
            .checked_mul(&base_r.checked_pow(si32).map_err(num_error)?)
            .map_err(num_error)?;
    }
    Ok(Some((base_r, coeff, slope)))
}

fn parse_exp_term(
    term: &Expr,
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut found_pow) = (Rat::one(), None);
    for factor in factors {
        if let Some(r) = crate::canon::eval::as_rat(factor) {
            coeff = coeff.checked_mul(&r).map_err(num_error)?;
        } else if let Expr::Pow(b, e) = factor
            && is_valid_base(b)
            && e.free_symbols().contains(var)
            && found_pow.is_none()
        {
            found_pow = Some((b.as_ref(), e.as_ref()));
        } else {
            return Ok(None);
        }
    }
    let Some((base, exp)) = found_pow else {
        return Ok(None);
    };
    let log_ratio = if base == candidate {
        Rat::one()
    } else {
        let target = log_target(base, candidate);
        let Some(r) = canon(&target)
            .ok()
            .and_then(|e| crate::canon::eval::as_rat(&e))
            .or_else(|| super::powers_logs_eval::eval_prime_log_rational(&target))
        else {
            return Ok(None);
        };
        r
    };
    let Some(poly) = UniPoly::from_expr(exp, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(1) {
        return Ok(None);
    }
    let slope = poly.coeff(1).checked_mul(&log_ratio).map_err(num_error)?;
    let shift = poly.coeff(0).checked_mul(&log_ratio).map_err(num_error)?;
    if !shift.is_zero() {
        let Some(shift_i) = shift.is_integer().then(|| shift.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        let Some(shift_i32) = i32::try_from(shift_i)
            .ok()
            .filter(|n| n.unsigned_abs() <= 16)
        else {
            return Ok(None);
        };
        let Some(base_rat) = crate::canon::eval::as_rat(candidate) else {
            return Ok(None);
        };
        let factor = base_rat.checked_pow(shift_i32).map_err(num_error)?;
        coeff = coeff.checked_mul(&factor).map_err(num_error)?;
    }
    Ok(Some((coeff, slope)))
}
