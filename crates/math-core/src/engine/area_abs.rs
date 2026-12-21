//! Piecewise definite and area integrals of `rest(x) + c * |p(x)|`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::kernels::KernelOutcome;
use super::{num, polynomial_roots};

/// Evaluates `∫_lower^upper (rest(x) + c * |p(x)|) dx` by splitting at real roots of `p`.
pub(crate) fn definite_abs_step(
    current: &Expr,
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((rest_poly, coeff, abs_poly)) = split_abs_poly(body, var)? else {
        return Ok(None);
    };
    let (Ok(Some(lo_s)), Ok(Some(hi_s))) = (
        QuadSurd::try_from_expr(lower),
        QuadSurd::try_from_expr(upper),
    ) else {
        return Ok(None);
    };
    let Some(all_roots) = polynomial_roots(&abs_poly) else {
        return Ok(None);
    };
    let flip = lo_s.cmp_real(&hi_s).ok() == Some(core::cmp::Ordering::Greater);
    let (start, end) = if flip { (hi_s, lo_s) } else { (lo_s, hi_s) };
    let zeros: Vec<QuadSurd> = all_roots
        .into_iter()
        .filter(|r| {
            r.cmp_real(&start).ok() == Some(core::cmp::Ordering::Greater)
                && r.cmp_real(&end).ok() == Some(core::cmp::Ordering::Less)
        })
        .collect();
    let mut points = vec![start];
    points.extend(zeros.iter().cloned());
    points.push(end);
    let (piece_vals, total) = eval_abs_pieces(&points, &rest_poly, &coeff, &abs_poly, flip)?;
    let abs_expr = abs_poly.to_expr(var);
    let abs_prim = poly_antiderivative(&abs_poly)?.to_expr(var);
    let zero_exprs: Vec<Expr> = zeros.into_iter().map(|z| z.to_expr()).collect();
    let value = canon(&total.to_expr())?;
    Ok(Some(super::super::m3_def_area_steps::definite_abs_outcome(
        current,
        var,
        &abs_expr,
        &abs_prim,
        &zero_exprs,
        piece_vals,
        value,
    )))
}

fn eval_abs_pieces(
    points: &[QuadSurd],
    rest_poly: &UniPoly,
    coeff: &Rat,
    abs_poly: &UniPoly,
    flip: bool,
) -> Result<(Vec<Expr>, QuadSurd), Unsupported> {
    let half = QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(2)).map_err(num)?);
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let mut piece_vals = Vec::new();
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        let mid = pair[0]
            .checked_add(&pair[1])
            .and_then(|s| s.checked_mul(&half))?;
        let sign = if abs_poly.eval_surd(&mid)?.sign_real()? == core::cmp::Ordering::Less {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
        let scale = coeff.checked_mul(&sign).map_err(num)?;
        let piece_poly = rest_poly.checked_add(&abs_poly.checked_scale(&scale)?)?;
        let prim = poly_antiderivative(&piece_poly)?;
        let val = prim
            .eval_surd(&pair[1])?
            .checked_sub(&prim.eval_surd(&pair[0])?)?;
        let signed_val = if flip {
            val.checked_mul(&neg_one)?
        } else {
            val
        };
        total = total.checked_add(&signed_val)?;
        piece_vals.push(canon(&signed_val.to_expr())?);
    }
    Ok((piece_vals, total))
}

fn split_abs_poly(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<(UniPoly, Rat, UniPoly)>, Unsupported> {
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut rest_terms = Vec::new();
    let mut found: Option<(Rat, UniPoly)> = None;
    for item in items {
        if let Some((c, inner)) = scaled_abs_term(item) {
            let Some(poly) = UniPoly::from_expr(inner, var)? else {
                return Ok(None);
            };
            if poly.degree().is_none_or(|d| d == 0 || d > 6) {
                return Ok(None);
            }
            match &mut found {
                None => found = Some((c, poly)),
                Some((prev_c, prev_p)) if *prev_p == poly => {
                    *prev_c = prev_c.checked_add(&c).map_err(num)?;
                }
                _ => return Ok(None),
            }
        } else {
            rest_terms.push(item.clone());
        }
    }
    let Some((coeff, abs_poly)) = found else {
        return Ok(None);
    };
    if coeff.is_zero() {
        return Ok(None);
    }
    let rest_poly = if rest_terms.is_empty() {
        UniPoly::zero()
    } else {
        let rest_expr = if rest_terms.len() == 1 {
            rest_terms.remove(0)
        } else {
            Expr::add(rest_terms)
        };
        let Some(p) = UniPoly::from_expr(&rest_expr, var)? else {
            return Ok(None);
        };
        p
    };
    Ok(Some((rest_poly, coeff, abs_poly)))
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
        if let Some(r) = crate::canon::eval::as_rat(item) {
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

fn poly_antiderivative(poly: &UniPoly) -> Result<UniPoly, Unsupported> {
    let Some(deg) = poly.degree() else {
        return Ok(UniPoly::zero());
    };
    let mut coeffs = vec![Rat::zero(); deg + 2];
    for (k, slot) in coeffs.iter_mut().enumerate().skip(1) {
        let c = poly.coeff(k - 1);
        if !c.is_zero() {
            let denom = Rat::from_i64(i64::try_from(k).unwrap_or(1));
            *slot = c.checked_div(&denom).map_err(num)?;
        }
    }
    UniPoly::from_coeffs(coeffs)
}
