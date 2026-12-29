//! Independent alignment and binary combination (`+`, `-`, `*`, `/`) for `Exp` in `math-cert`.
use super::super::super::arithmetic::constant;
use super::super::{CertError, Meter, Op, Q, Result, SignDomain, Value};
use super::alg::{
    affine_relation, alg_binary, alg_constant_value, alg_defined_mask, alg_scale, copy_alg,
    intersect_valid, is_exp_operand, strict_const, zero_alg,
};
use super::align::{add_diff_base_rat_shift, align_ratios, align_scales_for_add};
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, parse_affine_align, poly_deg, primitive_base, push_guard,
    rat_pow_checked,
};
use super::{Exp, Factored};
use crate::poly_q;

fn make_exp(scale: (Q, Value), ratio: (Q, Value), num: Vec<Q>, valid: Vec<bool>) -> Exp {
    Exp {
        scale_base: scale.0,
        scale_exp: Box::new(scale.1),
        ratio_base: ratio.0,
        ratio_exp: Box::new(ratio.1),
        num,
        den: vec![Q::one()],
        guards: Vec::new(),
        valid,
    }
}

pub(super) fn combine(
    op: Op,
    lhs: &Value,
    rhs: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    if matches!(lhs, Value::Factored(_)) || matches!(rhs, Value::Factored(_)) {
        if matches!(op, Op::Multiply | Op::Divide) {
            return Ok(Value::Factored(Box::new(Factored::combine(
                op, lhs, rhs, line, m,
            )?)));
        }
        if matches!(op, Op::Add | Op::Subtract) {
            if let Some(f) = Factored::try_add_sub(op, lhs, rhs, line, m)? {
                return Ok(Value::Factored(Box::new(f)));
            }
            if let Some(v) = super::super::logarithm::try_log_quotient_sum(op, lhs, rhs, line, m)? {
                return Ok(v);
            }
            return super::LinCombo::combine(op, lhs, rhs, line, m);
        }
        return Err(CertError::UnsupportedOperator);
    }
    let exp_res = match (lhs, rhs) {
        (Value::Exp(a), Value::Exp(d)) => combine_two(op, a, d, line, m)?,
        (Value::Exp(a), other) => {
            if let Some(c) = strict_const(other, m)? {
                let c_exp = Exp::constant_like(c, a, line, m)?;
                combine_two(op, a, &c_exp, line, m)?
            } else {
                None
            }
        }
        (other, Value::Exp(d)) => {
            if let Some(c) = strict_const(other, m)? {
                let c_exp = Exp::constant_like(c, d, line, m)?;
                combine_two(op, &c_exp, d, line, m)?
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some(e) = exp_res {
        return Ok(Value::Exp(Box::new(e)));
    }
    if matches!(op, Op::Multiply | Op::Divide) {
        return Ok(Value::Factored(Box::new(Factored::combine(
            op, lhs, rhs, line, m,
        )?)));
    }
    if matches!(op, Op::Add | Op::Subtract) {
        if let Some(f) = Factored::try_add_sub(op, lhs, rhs, line, m)? {
            return Ok(Value::Factored(Box::new(f)));
        }
        return super::LinCombo::combine(op, lhs, rhs, line, m);
    }
    Err(CertError::UnsupportedOperator)
}

fn combine_two(
    op: Op,
    a: &Exp,
    d: &Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let (mut lhs, mut rhs) = (a.duplicate(m)?, d.duplicate(m)?);
    if matches!(op, Op::Multiply | Op::Divide) && lhs.is_monomial() && rhs.is_monomial() {
        return combine_monomial_mul_div(op, lhs, rhs, line, m);
    }
    if matches!(op, Op::Add | Op::Subtract) && lhs.is_monomial() && rhs.is_monomial() {
        return combine_monomial_add_sub(op, lhs, rhs, line, m);
    }
    if matches!(op, Op::Multiply | Op::Divide) {
        return combine_general_mul_div(op, lhs, rhs, line, m);
    }
    combine_general_add_sub(op, &mut lhs, &mut rhs, line, m)
}

pub(super) fn combine_monomial_mul_div(
    op: Op,
    mut lhs: Exp,
    rhs: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let div = op == Op::Divide;
    if div && rhs.num.is_empty() {
        lhs.invalidate();
        return Ok(Some(lhs));
    }
    let c1 = lhs.num.first().cloned().unwrap_or_else(Q::zero);
    let c2 = rhs.num.first().cloned().unwrap_or_else(Q::zero);
    let coeff = if div {
        c1.checked_div(&c2, m.bits())?
    } else {
        c1.checked_mul(&c2, m.bits())?
    };
    lhs.valid = intersect_valid(&lhs.valid, &rhs.valid, m)?;
    if rhs.scale_base == Q::one() {
        let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
        lhs.valid = intersect_valid(&lhs.valid, &r_def, m)?;
        lhs.num = constant(coeff);
        return Ok(Some(lhs.normalize(line, m)?));
    }
    if lhs.scale_base == Q::one() {
        let l_def = alg_defined_mask(&lhs.scale_exp, line, m)?;
        let mut out = rhs;
        out.valid = intersect_valid(&lhs.valid, &l_def, m)?;
        out.num = constant(coeff);
        if div {
            let neg1 = Q::from_pair(-1, 1, m.bits())?;
            out.scale_exp = Box::new(alg_scale(&out.scale_exp, &neg1, line, m)?);
        }
        return Ok(Some(out.normalize(line, m)?));
    }
    if lhs.scale_base == rhs.scale_base {
        let op_e = if div { Op::Subtract } else { Op::Add };
        let next_exp = alg_binary(op_e, &lhs.scale_exp, &rhs.scale_exp, line, m)?;
        if let Some(d_const) = alg_constant_value(&next_exp, line, m)?
            && let Ok((d_int, 1)) = d_const.exponent()
            && let Some(shift) = rat_pow_checked(&lhs.scale_base, d_int, m)?
        {
            let e_def = alg_defined_mask(&next_exp, line, m)?;
            lhs.valid = intersect_valid(&lhs.valid, &e_def, m)?;
            lhs.scale_base = Q::one();
            lhs.scale_exp = Box::new(zero_alg(line));
            lhs.num = constant(coeff.checked_mul(&shift, m.bits())?);
            return Ok(Some(lhs.normalize(line, m)?));
        }
        if !is_exp_operand(&next_exp) {
            return Ok(None);
        }
        lhs.scale_exp = Box::new(next_exp);
        lhs.num = constant(coeff);
        return Ok(Some(lhs.normalize(line, m)?));
    }
    combine_diff_base_monomial_mul_div(div, coeff, lhs, rhs, line, m)
}

fn combine_diff_base_monomial_mul_div(
    div: bool,
    coeff: Q,
    mut lhs: Exp,
    rhs: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let Some((alpha, beta)) = affine_relation(&lhs.scale_exp, &rhs.scale_exp, line, m)? else {
        return Ok(None);
    };
    let Some((u, v, beta_int)) = parse_affine_align(&alpha, &beta) else {
        return Ok(None);
    };
    let eff_u = if div { -u } else { u };
    let eff_beta = if div { -beta_int } else { beta_int };
    let (Some(b1), Some(b2), Some(cb)) = (
        rat_pow_checked(&lhs.scale_base, i64::from(v), m)?,
        rat_pow_checked(&rhs.scale_base, eff_u, m)?,
        rat_pow_checked(&rhs.scale_base, eff_beta, m)?,
    ) else {
        return Ok(None);
    };
    let bits = m.bits();
    let combined_base = b1.checked_mul(&b2, bits)?;
    let next_c = coeff.checked_mul(&cb, bits)?;
    let inv_v = Q::from_pair(1, i64::from(v), bits)?;
    let base_exp = alg_scale(&lhs.scale_exp, &inv_v, line, m)?;
    let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
    lhs.valid = intersect_valid(&lhs.valid, &r_def, m)?;
    if combined_base == Q::one() {
        let l_def = alg_defined_mask(&base_exp, line, m)?;
        lhs.valid = intersect_valid(&lhs.valid, &l_def, m)?;
        lhs.scale_base = Q::one();
        lhs.scale_exp = Box::new(zero_alg(line));
        lhs.num = constant(next_c);
        return Ok(Some(lhs.normalize(line, m)?));
    }
    let Some((prim, k)) = primitive_base(&combined_base, m)? else {
        return Ok(None);
    };
    let kq = Q::from_pair(k, 1, bits)?;
    lhs.scale_base = prim;
    lhs.scale_exp = Box::new(alg_scale(&base_exp, &kq, line, m)?);
    lhs.num = constant(next_c);
    Ok(Some(lhs.normalize(line, m)?))
}

fn combine_monomial_add_sub(
    op: Op,
    lhs: Exp,
    rhs: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let c1 = lhs.num.first().cloned().unwrap_or_else(Q::zero);
    let c2_raw = rhs.num.first().cloned().unwrap_or_else(Q::zero);
    let c2 = if op == Op::Subtract {
        c2_raw.neg()
    } else {
        c2_raw
    };
    let valid = intersect_valid(&lhs.valid, &rhs.valid, m)?;
    if lhs.scale_base == Q::one() && rhs.scale_base == Q::one() {
        let l_def = alg_defined_mask(&lhs.scale_exp, line, m)?;
        let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
        let valid = intersect_valid(&intersect_valid(&valid, &l_def, m)?, &r_def, m)?;
        return Ok(Some(make_exp(
            (Q::one(), zero_alg(line)),
            (Q::one(), zero_alg(line)),
            constant(c1.checked_add(&c2, m.bits())?),
            valid,
        )));
    }
    if rhs.scale_base == Q::one() || lhs.scale_base == Q::one() {
        let (base, exp, dropped, poly) = if rhs.scale_base == Q::one() {
            (lhs.scale_base, lhs.scale_exp, rhs.scale_exp, vec![c2, c1])
        } else {
            (rhs.scale_base, rhs.scale_exp, lhs.scale_exp, vec![c1, c2])
        };
        let d_def = alg_defined_mask(&dropped, line, m)?;
        let valid = intersect_valid(&valid, &d_def, m)?;
        return Ok(Some(
            make_exp(
                (Q::one(), zero_alg(line)),
                (base, *exp),
                poly_q::trim_zeros(poly),
                valid,
            )
            .normalize(line, m)?,
        ));
    }
    if lhs.scale_base == rhs.scale_base {
        return add_same_base_monomials(c1, c2, lhs, rhs, valid, line, m);
    }
    add_diff_base_monomials(c1, c2, lhs, rhs, valid, line, m)
}

fn add_same_base_monomials(
    c1: Q,
    c2: Q,
    lhs: Exp,
    rhs: Exp,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let delta = alg_binary(Op::Subtract, &lhs.scale_exp, &rhs.scale_exp, line, m)?;
    if let Some(d_const) = alg_constant_value(&delta, line, m)? {
        let Ok((d_int, d_den)) = d_const.exponent() else {
            return Ok(None);
        };
        if d_den != 1 {
            return Ok(None);
        }
        let Some(shift) = rat_pow_checked(&lhs.scale_base, d_int, m)? else {
            return Ok(None);
        };
        let l_def = alg_defined_mask(&lhs.scale_exp, line, m)?;
        let valid = intersect_valid(&valid, &l_def, m)?;
        let bits = m.bits();
        let sum_c = c1.checked_mul(&shift, bits)?.checked_add(&c2, bits)?;
        return Ok(Some(
            make_exp(
                (rhs.scale_base, *rhs.scale_exp),
                (Q::one(), zero_alg(line)),
                constant(sum_c),
                valid,
            )
            .normalize(line, m)?,
        ));
    }
    if !is_exp_operand(&delta) {
        return Ok(None);
    }
    Ok(Some(
        make_exp(
            (rhs.scale_base.clone(), *rhs.scale_exp),
            (lhs.scale_base, delta),
            poly_q::trim_zeros(vec![c2, c1]),
            valid,
        )
        .normalize(line, m)?,
    ))
}

fn add_diff_base_monomials(
    c1: Q,
    c2: Q,
    lhs: Exp,
    rhs: Exp,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let Some((alpha, beta)) = affine_relation(&lhs.scale_exp, &rhs.scale_exp, line, m)? else {
        return Ok(None);
    };
    let Some((u, v, beta_int)) = parse_affine_align(&alpha, &beta) else {
        return add_diff_base_rat_shift(c1, c2, lhs, rhs, &alpha, &beta, valid, line, m);
    };
    let (Some(s1), Some(s2), Some(cb)) = (
        rat_pow_checked(&lhs.scale_base, i64::from(v), m)?,
        rat_pow_checked(&rhs.scale_base, u, m)?,
        rat_pow_checked(&rhs.scale_base, beta_int, m)?,
    ) else {
        return Ok(None);
    };
    let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
    let valid = intersect_valid(&valid, &r_def, m)?;
    let bits = m.bits();
    let inv_v = Q::from_pair(1, i64::from(v), bits)?;
    let common_exp = alg_scale(&lhs.scale_exp, &inv_v, line, m)?;
    let c2_eff = c2.checked_mul(&cb, bits)?;
    build_diff_base_sum(c1, c2_eff, s1, s2, common_exp, valid, line, m)
}

#[allow(clippy::too_many_arguments)]
fn build_diff_base_sum(
    c1: Q,
    c2_eff: Q,
    s1: Q,
    s2: Q,
    common_exp: Value,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    let bits = m.bits();
    let rho = s1.checked_div(&s2, bits)?;
    if rho == Q::one() {
        let Some((prim, k)) = primitive_base(&s2, m)? else {
            return Ok(None);
        };
        let kq = Q::from_pair(k, 1, bits)?;
        return Ok(Some(
            make_exp(
                (prim, alg_scale(&common_exp, &kq, line, m)?),
                (Q::one(), zero_alg(line)),
                constant(c1.checked_add(&c2_eff, bits)?),
                valid,
            )
            .normalize(line, m)?,
        ));
    }
    let Some((prim_rho, k_rho)) = primitive_base(&rho, m)? else {
        return Ok(None);
    };
    if k_rho.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) {
        return Ok(None);
    }
    let (out_scale, num) = if k_rho > 0 {
        let mut cs = vec![Q::zero(); k_rho as usize + 1];
        cs[0] = c2_eff;
        cs[k_rho as usize] = c1;
        (s2, poly_q::trim_zeros(cs))
    } else {
        let mag = k_rho.unsigned_abs() as usize;
        let mut cs = vec![Q::zero(); mag + 1];
        cs[0] = c1;
        cs[mag] = c2_eff;
        (s1, poly_q::trim_zeros(cs))
    };
    let mut out = make_exp(
        (out_scale, copy_alg(&common_exp, m)?),
        (prim_rho, common_exp),
        num,
        valid,
    );
    if !out.normalize_scale(line, m)? {
        return Ok(None);
    }
    Ok(Some(out.normalize(line, m)?))
}

fn combine_general_mul_div(
    op: Op,
    mut lhs: Exp,
    mut rhs: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    if !align_ratios(&mut lhs, &mut rhs, line, m)? {
        return Ok(None);
    }
    let make_scale = |e: &Exp, m: &mut Meter<'_>| -> Result<Exp> {
        Ok(make_exp(
            (e.scale_base.clone(), copy_alg(&e.scale_exp, m)?),
            (Q::one(), zero_alg(line)),
            vec![Q::one()],
            e.valid.clone(),
        ))
    };
    let (m1, m2) = (make_scale(&lhs, m)?, make_scale(&rhs, m)?);
    let Some(scale_out) = combine_monomial_mul_div(op, m1, m2, line, m)? else {
        return Ok(None);
    };
    lhs.scale_base = scale_out.scale_base;
    lhs.scale_exp = scale_out.scale_exp;
    lhs.valid = scale_out.valid;
    for g in rhs.guards {
        if !push_guard(&mut lhs.guards, &g, m)? {
            lhs.invalidate();
        }
    }
    let c_scale = scale_out.num.first().cloned().unwrap_or_else(Q::zero);
    let bits = m.bits();
    let cap = MAX_EXP_DEG.saturating_mul(2);
    let (dn1, dd1) = (poly_deg(&lhs.num), poly_deg(&lhs.den));
    let (dn2, dd2) = (poly_deg(&rhs.num), poly_deg(&rhs.den));
    if op == Op::Divide {
        if dn1 + dd2 > cap || dd1 + dn2 > cap {
            return Ok(None);
        }
        if rhs.num.is_empty() || !push_guard(&mut lhs.guards, &rhs.den, m)? {
            lhs.invalidate();
        }
        lhs.num = poly_q::poly_scale(&c_scale, &m.product(&lhs.num, &rhs.den)?, bits)?;
        lhs.den = m.product(&lhs.den, &rhs.num)?;
    } else {
        if dn1 + dn2 > cap || dd1 + dd2 > cap {
            return Ok(None);
        }
        lhs.num = poly_q::poly_scale(&c_scale, &m.product(&lhs.num, &rhs.num)?, bits)?;
        lhs.den = m.product(&lhs.den, &rhs.den)?;
    }
    Ok(Some(lhs.normalize(line, m)?))
}

fn combine_general_add_sub(
    op: Op,
    lhs: &mut Exp,
    rhs: &mut Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    if !align_ratios(lhs, rhs, line, m)? {
        return Ok(None);
    }
    if !align_scales_for_add(lhs, rhs, line, m)? {
        return Ok(None);
    }
    lhs.valid = intersect_valid(&lhs.valid, &rhs.valid, m)?;
    for g in &rhs.guards {
        if !push_guard(&mut lhs.guards, g, m)? {
            lhs.invalidate();
        }
    }
    let cap = MAX_EXP_DEG.saturating_mul(2);
    let (dn1, dd1) = (poly_deg(&lhs.num), poly_deg(&lhs.den));
    let (dn2, dd2) = (poly_deg(&rhs.num), poly_deg(&rhs.den));
    if (dn1 + dd2).max(dn2 + dd1) > cap || dd1 + dd2 > cap {
        return Ok(None);
    }
    let ad = m.product(&lhs.num, &rhs.den)?;
    let bc = m.product(&rhs.num, &lhs.den)?;
    lhs.num = m.combine(&ad, &bc, op == Op::Subtract)?;
    lhs.den = m.product(&lhs.den, &rhs.den)?;
    Ok(Some(lhs.duplicate(m)?.normalize(line, m)?))
}
