//! Quadratic-in-parameter leading-coefficient case splits for linear parametric inequalities.
#![forbid(unsafe_code)]

use crate::ast::{Condition, Expr, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::{Branch, condition, guard, ray_branch, zero_branches};

fn uni_discriminant(uni: &UniPoly) -> Result<Rat, Unsupported> {
    uni.coeff(1)
        .checked_mul(&uni.coeff(1))
        .and_then(|b2| {
            Rat::from_i64(4)
                .checked_mul(&uni.coeff(2))
                .and_then(|fa| fa.checked_mul(&uni.coeff(0)))
                .and_then(|fac| b2.checked_sub(&fac))
        })
        .map_err(super::super::poly_extract::num_error)
}

fn quadratic_coeff_roots(uni: &UniPoly) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let disc = uni_discriminant(uni)?;
    let Ok(Some(sqrt_d)) = disc.checked_exact_sqrt() else {
        return Ok(None);
    };
    let two_a = uni
        .coeff(2)
        .checked_mul(&Rat::from_i64(2))
        .map_err(super::super::poly_extract::num_error)?;
    let r_a = uni
        .coeff(1)
        .neg_val()
        .checked_sub(&sqrt_d)
        .and_then(|n| n.checked_div(&two_a))
        .map_err(super::super::poly_extract::num_error)?;
    let r_b = uni
        .coeff(1)
        .neg_val()
        .checked_add(&sqrt_d)
        .and_then(|n| n.checked_div(&two_a))
        .map_err(super::super::poly_extract::num_error)?;
    if r_a == r_b {
        return Ok(None);
    }
    Ok(Some(if r_a < r_b { (r_a, r_b) } else { (r_b, r_a) }))
}

pub(super) fn factored_linear_branches(
    op: RelOp,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    root: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Branch>>, Unsupported> {
    let expr = coefficient.to_expr();
    let syms = expr.free_symbols();
    let Some(param) = (syms.len() == 1).then(|| syms.into_iter().next()).flatten() else {
        return Ok(None);
    };
    let Some(uni) = UniPoly::from_expr(&expr, &param)?.filter(|u| u.degree() == Some(2)) else {
        return Ok(None);
    };
    let lead_neg = uni.coeff(2).is_negative();
    if let Some((q, scale)) = super::super::parametric_guards::perfect_square_poly(coefficient) {
        let mut out = vec![ray_branch(
            condition(vec![guard(RelOp::Neq, &q)?]),
            op,
            var,
            root,
            coefficient,
            scale.is_negative(),
        )?];
        let red = super::super::parametric::reduce_under_zero(constant, &q)?;
        out.extend(zero_branches(op, &red, guard(RelOp::Eq, &q)?, var)?);
        return Ok(Some(out));
    }
    if uni_discriminant(&uni)?.is_negative() {
        return Ok(Some(vec![ray_branch(
            Condition::empty(),
            op,
            var,
            root,
            coefficient,
            lead_neg,
        )?]));
    }
    let Some((r1, r2)) = quadratic_coeff_roots(&uni)? else {
        return Ok(None);
    };
    two_root_linear_branches(
        op,
        coefficient,
        constant,
        root,
        var,
        param,
        r1,
        r2,
        lead_neg,
    )
    .map(Some)
}

#[allow(clippy::too_many_arguments)]
fn two_root_linear_branches(
    op: RelOp,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    root: &Expr,
    var: &SymbolId,
    param: SymbolId,
    r1: Rat,
    r2: Rat,
    lead_neg: bool,
) -> Result<Vec<Branch>, Unsupported> {
    let p_var = MultiPoly::var(param);
    let f1 = p_var.checked_sub(&MultiPoly::constant(r1))?;
    let f2 = p_var.checked_sub(&MultiPoly::constant(r2))?;
    let mut out = vec![
        ray_branch(
            condition(vec![guard(RelOp::Lt, &f1)?, guard(RelOp::Lt, &f2)?]),
            op,
            var,
            root,
            coefficient,
            lead_neg,
        )?,
        ray_branch(
            condition(vec![guard(RelOp::Gt, &f1)?, guard(RelOp::Lt, &f2)?]),
            op,
            var,
            root,
            coefficient,
            !lead_neg,
        )?,
        ray_branch(
            condition(vec![guard(RelOp::Gt, &f1)?, guard(RelOp::Gt, &f2)?]),
            op,
            var,
            root,
            coefficient,
            lead_neg,
        )?,
    ];
    for f in [&f1, &f2] {
        let red = super::super::parametric::reduce_under_zero(constant, f)?;
        out.extend(zero_branches(op, &red, guard(RelOp::Eq, f)?, var)?);
    }
    Ok(out)
}
