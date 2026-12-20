//! Common-base exponential product/quotient/nested-power inequalities (`G^(E(x)) op 1`)
//! and positive-exponential factored polynomial inequalities (`P(x) * b^(m*x) op 0`).
#![forbid(unsafe_code)]

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_common_base::common_base_exp_diff;
use super::ineq_extra::{finish, holds, intervals_from_checks, relation, roots_of, sorted_roots};
use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};
use super::transcendental_eq::is_valid_base;

/// Solves common-base exponential product/quotient/nested-power inequalities (`G^(E(x)) op 1`)
/// and positive-exponential factored polynomial inequalities (`P(x) * b^(m*x) op 0`).
pub(super) fn exp_product_or_factored(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(out) = exp_product_ineq(current, problem, var)? {
        return Ok(Some(out));
    }
    exp_factored_poly(current, problem, var)
}

fn exp_product_ineq(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let Some((eff_op, diff_form, guards)) = common_base_exp_diff(op, left, right, var)? else {
        return Ok(None);
    };
    let mut crit = roots_of(&diff_form.numer)?;
    crit.extend(roots_of(&diff_form.denom)?);
    let critical = sorted_roots(crit)?;
    let check = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let d = diff_form.denom.eval_surd(pt)?;
        if d.is_zero() {
            return Ok(false);
        }
        let val = diff_form.numer.eval_surd(pt)?.checked_div(&d)?;
        Ok(holds(eff_op, val.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, op, chart_points, &guards)
}

fn exp_factored_poly(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let mut signed = Vec::new();
    flatten_signed(left, 1, &mut signed);
    flatten_signed(right, -1, &mut signed);
    let Some(poly) = extract_exp_factored_poly(&signed, var)? else {
        return Ok(None);
    };
    let critical = sorted_roots(roots_of(&poly)?)?;
    let check = |pt: &QuadSurd| Ok(holds(op, poly.eval_surd(pt)?.sign_real()?));
    let intervals = intervals_from_checks(&critical, check, check)?;
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, Vec::new())?;
    super::m2_sign_chart::attach(result, problem, var, op, chart_points, &[])
}

fn extract_exp_factored_poly(
    terms: &[(i8, &Expr)],
    var: &SymbolId,
) -> Result<Option<UniPoly>, Unsupported> {
    let mut common: Option<(Rat, Rat)> = None;
    let mut poly_terms = Vec::new();
    for &(sign, term) in terms {
        if matches!(term, Expr::Int(v) if v.is_zero()) {
            continue;
        }
        let Some((base_r, slope, poly_part)) = split_poly_exp_term(term, var)? else {
            return Ok(None);
        };
        if let Some((ref cb, ref cs)) = common {
            if *cb != base_r || *cs != slope {
                return Ok(None);
            }
        } else {
            common = Some((base_r, slope));
        }
        poly_terms.push(if sign < 0 {
            Expr::mul(vec![Expr::int(-1), poly_part])
        } else {
            poly_part
        });
    }
    if common.is_none() || poly_terms.is_empty() {
        return Ok(None);
    }
    let Some(poly) = UniPoly::from_expr(&Expr::add(poly_terms), var)? else {
        return Ok(None);
    };
    Ok(poly.degree().is_some_and(|d| d >= 1).then_some(poly))
}

fn split_poly_exp_term(
    term: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat, Expr)>, Unsupported> {
    let factors = match term {
        Expr::Mul(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut found_pow, mut rest) = (None, Vec::new());
    for f in factors {
        if let Expr::Pow(b, e) = f
            && is_valid_base(b)
            && e.free_symbols().contains(var)
            && found_pow.is_none()
        {
            found_pow = Some((b.as_ref(), e.as_ref()));
        } else {
            rest.push(f.clone());
        }
    }
    let Some((base, exp)) = found_pow else {
        return Ok(None);
    };
    let Some(base_r) = crate::canon::eval::as_rat(&canon(base)?) else {
        return Ok(None);
    };
    let Some(exp_poly) = UniPoly::from_expr(exp, var)? else {
        return Ok(None);
    };
    if exp_poly.degree() != Some(1) {
        return Ok(None);
    }
    let (slope, shift) = (exp_poly.coeff(1), exp_poly.coeff(0));
    if !shift.is_zero() {
        let Some(si) = shift.is_integer().then(|| shift.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        let Some(si32) = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16) else {
            return Ok(None);
        };
        rest.push(rat_expr(&base_r.checked_pow(si32).map_err(num_error)?));
    }
    let poly_expr = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    if UniPoly::from_expr(&poly_expr, var)?.is_none() {
        return Ok(None);
    }
    Ok(Some((base_r, slope, poly_expr)))
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}
