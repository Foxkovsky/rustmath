//! Algebraic boundaries of sums of radicals, before specializing the parameter.
#![forbid(unsafe_code)]
use super::ir::{BiPoly, RadAbsExpr};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn push_bipoly(bp: &BiPoly, x_polys: &mut Vec<BiPoly>, p_polys: &mut Vec<UniPoly>) {
    match bp.deg_x() {
        None => {}
        Some(0) => {
            if let Some(c) = bp.coeffs.first() {
                p_polys.push(c.clone());
            }
        }
        Some(_) if !x_polys.contains(bp) => {
            x_polys.push(bp.clone());
        }
        Some(_) => {}
    }
}

/// Collects squaring-projected `BiPoly`s from an `Abs`-free sum/radical expression.
pub(super) fn collect_sum_bipolys(
    expr: &RadAbsExpr,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    let (f, guards) = expr.normalize()?;
    push_bipoly(&f.den, x_polys, p_polys);
    for e in guards.boundaries() {
        push_bipoly(e, x_polys, p_polys);
    }
    match (&f.r1, &f.r2) {
        (None, None) => {
            push_bipoly(&f.p0, x_polys, p_polys);
            Some(())
        }
        (Some((c1, r1)), None) => {
            push_bipoly(r1, x_polys, p_polys);
            push_bipoly(c1, x_polys, p_polys);
            push_bipoly(&f.p0, x_polys, p_polys);
            let sq = c1
                .checked_mul(c1)?
                .checked_mul(r1)?
                .checked_sub(&f.p0.checked_mul(&f.p0)?)?;
            push_bipoly(&sq, x_polys, p_polys);
            Some(())
        }
        (Some((c1, r1)), Some((c2, r2))) => {
            collect_two_sym_rad(&f.p0, c1, r1, c2, r2, x_polys, p_polys)
        }
        (None, Some(_)) => None,
    }
}

fn collect_two_sym_rad(
    p0: &BiPoly,
    c1: &BiPoly,
    r1: &BiPoly,
    c2: &BiPoly,
    r2: &BiPoly,
    x_polys: &mut Vec<BiPoly>,
    p_polys: &mut Vec<UniPoly>,
) -> Option<()> {
    push_bipoly(r1, x_polys, p_polys);
    push_bipoly(r2, x_polys, p_polys);
    // The squared relation alone does not choose the original conjugate.
    for term in [p0, c1, c2] {
        push_bipoly(term, x_polys, p_polys);
    }
    let a = c1.checked_mul(c1)?.checked_mul(r1)?;
    let b = c2.checked_mul(c2)?.checked_mul(r2)?;
    let p0_2 = p0.checked_mul(p0)?;
    let diff_ab = a.checked_sub(&b)?;
    let sum_ab = a.checked_add(&b)?;
    let two = BiPoly::from_param(UniPoly::constant(Rat::from_i64(2)));
    let mid = two.checked_mul(&p0_2.checked_mul(&sum_ab)?)?;
    let p0_4 = p0_2.checked_mul(&p0_2)?;
    let t = diff_ab
        .checked_mul(&diff_ab)?
        .checked_sub(&mid)?
        .checked_add(&p0_4)?;
    push_bipoly(&t, x_polys, p_polys);
    Some(())
}
