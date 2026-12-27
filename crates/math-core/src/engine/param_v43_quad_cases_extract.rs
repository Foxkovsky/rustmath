//! Factored polynomial, split-quadratic, and rational AST extractor for Part B.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::cases::{FactoredParam, LinFactor};
use super::subst::{const_i64, flip_op};

pub(super) fn extract_factored(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
) -> Option<FactoredParam> {
    if rhs == &Expr::int(0)
        && let Some(fp) = extract_syntactic_product(op, lhs, var)
    {
        return Some(fp);
    }
    if lhs == &Expr::int(0)
        && let Some(fp) = extract_syntactic_product(flip_op(op), rhs, var)
    {
        return Some(fp);
    }
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let (num, den) = extract_multivar_rational(&diff).ok()??;
    let mut fp = FactoredParam {
        op,
        var: var.clone(),
        lead_scale: Rat::one(),
        lead_factors: Vec::new(),
        factors: Vec::new(),
    };
    decompose_poly(&num, 1, var, &mut fp)?;
    if den != MultiPoly::one() {
        decompose_poly(&den, -1, var, &mut fp)?;
    }
    Some(fp)
}

fn extract_syntactic_product(op: RelOp, expr: &Expr, var: &SymbolId) -> Option<FactoredParam> {
    let mut fp = FactoredParam {
        op,
        var: var.clone(),
        lead_scale: Rat::one(),
        lead_factors: Vec::new(),
        factors: Vec::new(),
    };
    crate::poly::sign_product::visit(expr, const_i64, |mp, mult| {
        decompose_poly(mp, mult, var, &mut fp)
    })?;
    Some(fp)
}

fn decompose_poly(mp: &MultiPoly, mult: i32, var: &SymbolId, fp: &mut FactoredParam) -> Option<()> {
    if mp.is_zero() {
        return None;
    }
    if let Some(c) = mp.as_constant() {
        let p = c.checked_pow(mult).ok()?;
        fp.lead_scale = fp.lead_scale.checked_mul(&p).ok()?;
        return Some(());
    }
    match mp.degree_in(var) {
        0 => {
            fp.lead_factors.push((mp.clone(), mult));
            Some(())
        }
        1 => {
            let c = mp.coeffs_in(var);
            let c1 = c.get(&1)?.clone();
            let c0 = c.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
            fp.factors.push(LinFactor { c1, c0, mult });
            Some(())
        }
        2 => split_quadratic_factor(mp, mult, var, fp),
        _ => None,
    }
}

fn split_quadratic_factor(
    mp: &MultiPoly,
    mult: i32,
    var: &SymbolId,
    fp: &mut FactoredParam,
) -> Option<()> {
    let factors = crate::poly::parameter::quadratic_divisors(mp, var, |disc| {
        if disc.is_zero() {
            return Some(MultiPoly::zero());
        }
        if let Some(value) = disc.as_constant() {
            return Some(MultiPoly::constant(value.checked_exact_sqrt().ok()??));
        }
        let (q, scale) = super::super::parametric_guards::perfect_square_poly(disc)?;
        q.checked_scale(&scale.checked_exact_sqrt().ok()??).ok()
    })?;
    for [c0, c1] in factors {
        fp.factors.push(LinFactor { c0, c1, mult });
    }
    Some(())
}
