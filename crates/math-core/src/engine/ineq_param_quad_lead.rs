//! Parametric factored quadratic inequalities with linear-in-parameter leading coefficient:
//! `a(p)*x^2 + b(p)*x + c(p) op 0` where `a(p)` is linear in a single parameter `p`
//! and `b(p)^2 - 4*a(p)*c(p) = s * q(p)^2` with `s > 0` a rational square and `deg_p(q) <= 1`.
//!
//! Splits the parameter line at `a(p) = 0` (degenerate degree drop to linear/constant)
//! and `q(p) = 0` (double-root collision) into an exhaustive, mutually exclusive partition.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Answer, Expr, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ineq_param::{Branch, branch, condition, flip, guard, obligation_for, ratio};
use super::ineq_param_quad::{
    all_reals, distinct_roots_answer, double_root_answer, no_solution, ray,
};
use super::poly_extract::{num_error, rat_expr};

struct LeadQuadSpec {
    param: SymbolId,
    q_scaled: MultiPoly,
    a_root: Rat,
    q_root: Option<Rat>,
}

/// True when `a(p)*x^2 + b(p)*x + c(p) op 0` is a supported parameter-leading factored quadratic.
pub(super) fn is_supported_lead_quad(
    a_poly: &MultiPoly,
    b_poly: &MultiPoly,
    c_poly: &MultiPoly,
    var: &SymbolId,
) -> bool {
    parse_spec(a_poly, b_poly, c_poly, var).is_some()
}

/// Builds the complete branch partition for `a(p)*x^2 + b(p)*x + c(p) op 0`.
pub(super) fn lead_quad_branches(
    op: RelOp,
    a_poly: &MultiPoly,
    b_poly: &MultiPoly,
    c_poly: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let Some(spec) = parse_spec(a_poly, b_poly, c_poly, var) else {
        return Ok(Vec::new());
    };
    let mut crits = vec![spec.a_root.clone()];
    if let Some(qr) = &spec.q_root
        && !crits.contains(qr)
    {
        crits.push(qr.clone());
    }
    crits.sort();
    let two_a = a_poly.checked_scale(&Rat::from_i64(2))?;
    let neg_b = b_poly.checked_neg()?;
    let r_minus = ratio(&neg_b.checked_sub(&spec.q_scaled)?, &two_a)?;
    let r_plus = ratio(&neg_b.checked_add(&spec.q_scaled)?, &two_a)?;
    assemble_partition(
        op,
        &spec,
        (&crits, a_poly, b_poly, c_poly),
        (&r_minus, &r_plus),
        var,
    )
}

fn assemble_partition(
    op: RelOp,
    spec: &LeadQuadSpec,
    polys: (&[Rat], &MultiPoly, &MultiPoly, &MultiPoly),
    roots: (&Expr, &Expr),
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let (crits, a_poly, b_poly, c_poly) = polys;
    let p_var = MultiPoly::var(spec.param.clone());
    let (one, two) = (Rat::one(), Rat::from_i64(2));
    let mut out = Vec::with_capacity(2 * crits.len() + 1);
    let left_mid = crits[0].checked_sub(&one).map_err(num_error)?;
    let left_cond = bound_cond(&p_var, None, Some(&crits[0]))?;
    out.push(open_region_branch(
        left_cond, op, spec, a_poly, &left_mid, roots, var,
    )?);
    for (idx, c_val) in crits.iter().enumerate() {
        let eq_cond = condition(vec![guard(
            RelOp::Eq,
            &p_var.checked_sub(&MultiPoly::constant(c_val.clone()))?,
        )?]);
        out.push(point_branch(
            eq_cond,
            op,
            &spec.param,
            a_poly,
            b_poly,
            c_poly,
            c_val,
            var,
        )?);
        if let Some(next_val) = crits.get(idx + 1) {
            let mid = c_val
                .checked_add(next_val)
                .and_then(|s| s.checked_div(&two))
                .map_err(num_error)?;
            let cond = bound_cond(&p_var, Some(c_val), Some(next_val))?;
            out.push(open_region_branch(
                cond, op, spec, a_poly, &mid, roots, var,
            )?);
        }
    }
    let last = crits.last().ok_or(Unsupported::OutOfScope("empty"))?;
    let right_mid = last.checked_add(&one).map_err(num_error)?;
    let right_cond = bound_cond(&p_var, Some(last), None)?;
    out.push(open_region_branch(
        right_cond, op, spec, a_poly, &right_mid, roots, var,
    )?);
    Ok(out)
}

fn bound_cond(
    p_var: &MultiPoly,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
) -> Result<crate::ast::Condition, Unsupported> {
    let mut guards = Vec::with_capacity(2);
    if let Some(v) = lo {
        guards.push(guard(
            RelOp::Gt,
            &p_var.checked_sub(&MultiPoly::constant(v.clone()))?,
        )?);
    }
    if let Some(v) = hi {
        guards.push(guard(
            RelOp::Lt,
            &p_var.checked_sub(&MultiPoly::constant(v.clone()))?,
        )?);
    }
    Ok(condition(guards))
}

fn parse_spec(
    a_poly: &MultiPoly,
    b_poly: &MultiPoly,
    c_poly: &MultiPoly,
    var: &SymbolId,
) -> Option<LeadQuadSpec> {
    let mut syms = a_poly.to_expr().free_symbols();
    syms.extend(b_poly.to_expr().free_symbols());
    syms.extend(c_poly.to_expr().free_symbols());
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if a_poly.degree_in(&param) != 1 || b_poly.degree_in(&param) > 1 || c_poly.degree_in(&param) > 1
    {
        return None;
    }
    let a_root = linear_root(a_poly, &param)?;
    let four_a_c = a_poly
        .checked_mul(c_poly)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    let disc = b_poly
        .checked_mul(b_poly)
        .ok()?
        .checked_sub(&four_a_c)
        .ok()?;
    let q_scaled = if disc.is_zero() {
        MultiPoly::zero()
    } else if let Some(d_const) = disc.as_constant() {
        if d_const.is_negative() {
            return None;
        }
        let sqrt_d = d_const.checked_exact_sqrt().ok()??;
        MultiPoly::constant(sqrt_d)
    } else {
        let (q, scale) = super::parametric_guards::perfect_square_poly(&disc)?;
        let sqrt_scale = scale.checked_exact_sqrt().ok()??;
        q.checked_scale(&sqrt_scale).ok()?
    };
    let q_deg = q_scaled.degree_in(&param);
    if q_deg > 1 {
        return None;
    }
    let q_root = if q_deg == 1 {
        Some(linear_root(&q_scaled, &param)?)
    } else {
        None
    };
    Some(LeadQuadSpec {
        param,
        q_scaled,
        a_root,
        q_root,
    })
}

fn linear_root(poly: &MultiPoly, param: &SymbolId) -> Option<Rat> {
    let coeffs = poly.coeffs_in(param);
    let c1 = coeffs.get(&1)?.as_constant()?;
    if c1.is_zero() {
        return None;
    }
    let c0 = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    c0.neg_val().checked_div(c1).ok()
}

fn eval_linear(poly: &MultiPoly, param: &SymbolId, val: &Rat) -> Option<Rat> {
    let coeffs = poly.coeffs_in(param);
    let c1 = coeffs
        .get(&1)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    let c0 = coeffs
        .get(&0)
        .and_then(MultiPoly::as_constant)
        .cloned()
        .unwrap_or_else(Rat::zero);
    c1.checked_mul(val).ok()?.checked_add(&c0).ok()
}

fn open_region_branch(
    cond: crate::ast::Condition,
    op: RelOp,
    spec: &LeadQuadSpec,
    a_poly: &MultiPoly,
    sample: &Rat,
    roots: (&Expr, &Expr),
    var: &SymbolId,
) -> Result<Branch, Unsupported> {
    let a_val =
        eval_linear(a_poly, &spec.param, sample).ok_or(Unsupported::OutOfScope("param_eval"))?;
    let eff_op = if a_val.is_negative() { flip(op) } else { op };
    let ans = if spec.q_scaled.is_zero() {
        double_root_answer(eff_op, roots.0.clone(), var)?
    } else {
        let q_val = eval_linear(&spec.q_scaled, &spec.param, sample)
            .ok_or(Unsupported::OutOfScope("param_eval"))?;
        let (lo, hi) = if q_val.is_positive() == a_val.is_positive() {
            (roots.0.clone(), roots.1.clone())
        } else {
            (roots.1.clone(), roots.0.clone())
        };
        distinct_roots_answer(eff_op, lo, hi, var)?
    };
    let obl = obligation_for(&ans);
    Ok(branch(cond, ans, obl))
}

#[allow(clippy::too_many_arguments)]
fn point_branch(
    cond: crate::ast::Condition,
    op: RelOp,
    param: &SymbolId,
    a_poly: &MultiPoly,
    b_poly: &MultiPoly,
    c_poly: &MultiPoly,
    val: &Rat,
    var: &SymbolId,
) -> Result<Branch, Unsupported> {
    let av = eval_linear(a_poly, param, val).ok_or(Unsupported::OutOfScope("param_eval"))?;
    let bv = eval_linear(b_poly, param, val).ok_or(Unsupported::OutOfScope("param_eval"))?;
    let cv = eval_linear(c_poly, param, val).ok_or(Unsupported::OutOfScope("param_eval"))?;
    let ans = if av.is_zero() {
        if bv.is_zero() {
            const_answer(op, &cv, var)
        } else {
            let root = cv.neg_val().checked_div(&bv).map_err(num_error)?;
            let eff_op = if bv.is_negative() { flip(op) } else { op };
            ray(var, eff_op, rat_expr(&root))?
        }
    } else {
        let two_a = av.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
        let root = bv.neg_val().checked_div(&two_a).map_err(num_error)?;
        let eff_op = if av.is_negative() { flip(op) } else { op };
        double_root_answer(eff_op, rat_expr(&root), var)?
    };
    let obl = obligation_for(&ans);
    Ok(branch(cond, ans, obl))
}

fn const_answer(op: RelOp, val: &Rat, var: &SymbolId) -> Answer {
    let sign = if val.is_positive() {
        Ordering::Greater
    } else if val.is_negative() {
        Ordering::Less
    } else {
        Ordering::Equal
    };
    let ok = match op {
        RelOp::Lt => sign == Ordering::Less,
        RelOp::Le => sign != Ordering::Greater,
        RelOp::Gt => sign == Ordering::Greater,
        RelOp::Ge => sign != Ordering::Less,
        RelOp::Neq => sign != Ordering::Equal,
        RelOp::Eq => sign == Ordering::Equal,
    };
    if ok { all_reals(var) } else { no_solution() }
}
