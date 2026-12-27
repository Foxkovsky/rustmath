//! Critical values of a specialized sum, including zeros of its original denominators.
#![forbid(unsafe_code)]
use super::eval_poly::poly_rad_roots;
use super::eval_x::CxExpr;
use super::ir::RadNum;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::surd_poly::{poly_add, poly_mul, poly_scale, poly_sub};

pub(super) fn collect_abs_free_crit(expr: &CxExpr, out: &mut Vec<RadNum>) -> Option<()> {
    match expr {
        CxExpr::Poly(cs) => {
            out.extend(poly_rad_roots(cs)?);
            Some(())
        }
        CxExpr::Sqrt(inner) => collect_abs_free_crit(inner, out),
        CxExpr::Mul(xs) => xs.iter().try_for_each(|x| collect_abs_free_crit(x, out)),
        CxExpr::Div(n, d) => {
            collect_abs_free_crit(n, out)?;
            collect_abs_free_crit(d, out)
        }
        CxExpr::Add(_) => collect_sum_crit(expr, out),
        CxExpr::Abs(_) => None,
    }
}

fn collect_sum_crit(expr: &CxExpr, out: &mut Vec<RadNum>) -> Option<()> {
    let (form, guards) = expr.normalize()?;
    out.extend(poly_rad_roots(&form.den)?);
    for rad in guards.boundaries() {
        out.extend(poly_rad_roots(rad)?);
    }
    match (&form.r1, &form.r2) {
        (None, None) => {
            out.extend(poly_rad_roots(&form.p0)?);
            Some(())
        }
        (Some((c1, r1)), None) => {
            out.extend(poly_rad_roots(r1)?);
            out.extend(poly_rad_roots(c1)?);
            out.extend(poly_rad_roots(&form.p0)?);
            let sq = poly_sub(
                &poly_mul(&poly_mul(c1, c1)?, r1)?,
                &poly_mul(&form.p0, &form.p0)?,
            )?;
            out.extend(poly_rad_roots(&sq)?);
            Some(())
        }
        (Some((c1, r1)), Some((c2, r2))) => collect_two_rad_crit(&form.p0, c1, r1, c2, r2, out),
        (None, Some(_)) => None,
    }
}

fn collect_two_rad_crit(
    p0: &[QuadSurd],
    c1: &[QuadSurd],
    r1: &[QuadSurd],
    c2: &[QuadSurd],
    r2: &[QuadSurd],
    out: &mut Vec<RadNum>,
) -> Option<()> {
    out.extend(poly_rad_roots(r1)?);
    out.extend(poly_rad_roots(r2)?);
    // If the product of the four conjugates vanishes identically, the
    // vanishing factor can change where one of the three terms is zero.
    for term in [p0, c1, c2] {
        out.extend(poly_rad_roots(term)?);
    }
    let a = poly_mul(&poly_mul(c1, c1)?, r1)?;
    let b = poly_mul(&poly_mul(c2, c2)?, r2)?;
    let p0_sq = poly_mul(p0, p0)?;
    let diff_ab = poly_sub(&a, &b)?;
    let sum_ab = poly_add(&a, &b)?;
    let two_p0_sum = poly_scale(&poly_mul(&p0_sq, &sum_ab)?, &Rat::from_i64(2))?;
    let p0_4 = poly_mul(&p0_sq, &p0_sq)?;
    let t = poly_add(
        &poly_sub(&poly_mul(&diff_ab, &diff_ab)?, &two_p0_sum)?,
        &p0_4,
    )?;
    out.extend(poly_rad_roots(&t)?);
    Some(())
}
