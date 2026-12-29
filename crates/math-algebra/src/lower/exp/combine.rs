//! Alignment and binary combination (`+`, `-`, `*`, `/`) for `Exp` in `math-algebra`.
use super::super::{Budget, Cover, Error, Item, Poly, Q, Result};
use super::alg::{
    affine_relation, alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, copy_alg,
    is_exp_operand, strict_const, zero_alg,
};
use super::align::{add_diff_base_rat_shift, align_ratios, align_scales_for_add};
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, parse_affine_align, primitive_base, push_guard, rat_pow_checked,
};
use super::{Exp, Factored};
use math_kernel::op;

pub(super) fn combine(
    cover: &mut Cover,
    name: &str,
    lhs: &Item,
    rhs: &Item,
    b: &mut Budget,
) -> Result<Item> {
    if matches!(lhs, Item::Factored(_)) || matches!(rhs, Item::Factored(_)) {
        if matches!(name, op::MUL | op::DIV) {
            return Ok(Item::Factored(Box::new(Factored::combine(
                name, lhs, rhs, b,
            )?)));
        }
        if matches!(name, op::ADD | op::SUB) {
            if let Some(f) = Factored::try_add_sub(cover, name, lhs, rhs, b)? {
                return Ok(Item::Factored(Box::new(f)));
            }
            if let Some(v) =
                super::super::logarithm::try_log_quotient_sum(cover, name, lhs, rhs, b)?
            {
                return Ok(v);
            }
            return super::LinCombo::combine(cover, name, lhs, rhs, b);
        }
        return Err(Error::Unsupported("cannot add factored exponential terms"));
    }
    let exp_res = match (lhs, rhs) {
        (Item::Exp(a), Item::Exp(d)) => combine_two(cover, name, a, d, b)?,
        (Item::Exp(a), other) => {
            if let Some(c) = strict_const(other, b)? {
                let c_exp = Exp::constant_like(c, a, b)?;
                combine_two(cover, name, a, &c_exp, b)?
            } else {
                None
            }
        }
        (other, Item::Exp(d)) => {
            if let Some(c) = strict_const(other, b)? {
                let c_exp = Exp::constant_like(c, d, b)?;
                combine_two(cover, name, &c_exp, d, b)?
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some(e) = exp_res {
        return Ok(Item::Exp(Box::new(e)));
    }
    if matches!(name, op::MUL | op::DIV) {
        return Ok(Item::Factored(Box::new(Factored::combine(
            name, lhs, rhs, b,
        )?)));
    }
    if matches!(name, op::ADD | op::SUB) {
        if let Some(f) = Factored::try_add_sub(cover, name, lhs, rhs, b)? {
            return Ok(Item::Factored(Box::new(f)));
        }
        return super::LinCombo::combine(cover, name, lhs, rhs, b);
    }
    Err(Error::Unsupported("incompatible exponential operands"))
}

fn combine_two(
    cover: &mut Cover,
    name: &str,
    a: &Exp,
    d: &Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let (mut lhs, mut rhs) = (a.duplicate(b)?, d.duplicate(b)?);
    if matches!(name, op::MUL | op::DIV) && lhs.is_monomial() && rhs.is_monomial() {
        return combine_monomial_mul_div(cover, name, lhs, rhs, b);
    }
    if matches!(name, op::ADD | op::SUB) && lhs.is_monomial() && rhs.is_monomial() {
        return combine_monomial_add_sub(cover, name, lhs, rhs, b);
    }
    if matches!(name, op::MUL | op::DIV) {
        return combine_general_mul_div(cover, name, lhs, rhs, b);
    }
    combine_general_add_sub(cover, name, &mut lhs, &mut rhs, b)
}

pub(super) fn combine_monomial_mul_div(
    cover: &mut Cover,
    name: &str,
    mut lhs: Exp,
    rhs: Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let div = name == op::DIV;
    if div && rhs.num.is_zero() {
        lhs.invalid = true;
        return Ok(Some(lhs));
    }
    let (c1, c2) = (lhs.num.coefficient(0), rhs.num.coefficient(0));
    let coeff = if div {
        c1.div(&c2, b)?
    } else {
        c1.mul(&c2, b)?
    };
    lhs.invalid |= rhs.invalid;
    if rhs.scale_base.is_one() {
        alg_domain_cuts(cover, &rhs.scale_exp, b)?;
        lhs.num = Poly::constant(coeff);
        return Ok(Some(lhs.normalize(cover, b)?));
    }
    if lhs.scale_base.is_one() {
        alg_domain_cuts(cover, &lhs.scale_exp, b)?;
        let mut out = rhs;
        out.invalid |= lhs.invalid;
        out.num = Poly::constant(coeff);
        if div {
            out.scale_exp = Box::new(alg_scale(cover, &out.scale_exp, &Q::from(-1), b)?);
        }
        return Ok(Some(out.normalize(cover, b)?));
    }
    if lhs.scale_base == rhs.scale_base {
        let op_e = if div { op::SUB } else { op::ADD };
        let next_exp = alg_binary(cover, op_e, &lhs.scale_exp, &rhs.scale_exp, b)?;
        if let Some(d_const) = alg_constant_value(&next_exp, b)?
            && let Some(d_int) = d_const.integer()
            && let Some(shift) = rat_pow_checked(&lhs.scale_base, d_int, b)?
        {
            alg_domain_cuts(cover, &next_exp, b)?;
            lhs.scale_base = Q::one();
            lhs.scale_exp = Box::new(zero_alg());
            lhs.num = Poly::constant(coeff.mul(&shift, b)?);
            return Ok(Some(lhs.normalize(cover, b)?));
        }
        if !is_exp_operand(&next_exp) {
            return Ok(None);
        }
        lhs.scale_exp = Box::new(next_exp);
        lhs.num = Poly::constant(coeff);
        return Ok(Some(lhs.normalize(cover, b)?));
    }
    combine_diff_base_monomial_mul_div(cover, div, coeff, lhs, rhs, b)
}

fn combine_diff_base_monomial_mul_div(
    cover: &mut Cover,
    div: bool,
    coeff: Q,
    mut lhs: Exp,
    rhs: Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let Some((alpha, beta)) = affine_relation(cover, &lhs.scale_exp, &rhs.scale_exp, b)? else {
        return Ok(None);
    };
    let Some((u, v, beta_int)) = parse_affine_align(&alpha, &beta) else {
        return Ok(None);
    };
    let eff_u = if div { -u } else { u };
    let eff_beta = if div { -beta_int } else { beta_int };
    let (Some(b1), Some(b2), Some(cb)) = (
        rat_pow_checked(&lhs.scale_base, i64::from(v), b)?,
        rat_pow_checked(&rhs.scale_base, eff_u, b)?,
        rat_pow_checked(&rhs.scale_base, eff_beta, b)?,
    ) else {
        return Ok(None);
    };
    let combined_base = b1.mul(&b2, b)?;
    let next_c = coeff.mul(&cb, b)?;
    let base_exp = alg_scale(cover, &lhs.scale_exp, &Q::ratio(1, i64::from(v))?, b)?;
    alg_domain_cuts(cover, &rhs.scale_exp, b)?;
    if combined_base.is_one() {
        alg_domain_cuts(cover, &base_exp, b)?;
        lhs.scale_base = Q::one();
        lhs.scale_exp = Box::new(zero_alg());
        lhs.num = Poly::constant(next_c);
        return Ok(Some(lhs.normalize(cover, b)?));
    }
    let Some((prim, k)) = primitive_base(&combined_base, b)? else {
        return Ok(None);
    };
    lhs.scale_base = prim;
    lhs.scale_exp = Box::new(alg_scale(cover, &base_exp, &Q::from(k), b)?);
    lhs.num = Poly::constant(next_c);
    Ok(Some(lhs.normalize(cover, b)?))
}

fn combine_monomial_add_sub(
    cover: &mut Cover,
    name: &str,
    lhs: Exp,
    rhs: Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let c1 = lhs.num.coefficient(0);
    let c2 = if name == op::SUB {
        rhs.num.coefficient(0).neg()
    } else {
        rhs.num.coefficient(0)
    };
    let invalid = lhs.invalid || rhs.invalid;
    if lhs.scale_base.is_one() && rhs.scale_base.is_one() {
        alg_domain_cuts(cover, &lhs.scale_exp, b)?;
        alg_domain_cuts(cover, &rhs.scale_exp, b)?;
        return Ok(Some(Exp {
            scale_base: Q::one(),
            scale_exp: Box::new(zero_alg()),
            ratio_base: Q::one(),
            ratio_exp: Box::new(zero_alg()),
            num: Poly::constant(c1.add(&c2, b)?),
            den: Poly::one(),
            guards: Vec::new(),
            invalid,
        }));
    }
    if rhs.scale_base.is_one() || lhs.scale_base.is_one() {
        let (base, exp, dropped, poly) = if rhs.scale_base.is_one() {
            (
                lhs.scale_base,
                lhs.scale_exp,
                rhs.scale_exp,
                Poly::from_coefficients(vec![c2, c1]),
            )
        } else {
            (
                rhs.scale_base,
                rhs.scale_exp,
                lhs.scale_exp,
                Poly::from_coefficients(vec![c1, c2]),
            )
        };
        alg_domain_cuts(cover, &dropped, b)?;
        return Ok(Some(
            Exp {
                scale_base: Q::one(),
                scale_exp: Box::new(zero_alg()),
                ratio_base: base,
                ratio_exp: exp,
                num: poly,
                den: Poly::one(),
                guards: Vec::new(),
                invalid,
            }
            .normalize(cover, b)?,
        ));
    }
    if lhs.scale_base == rhs.scale_base {
        return add_same_base_monomials(cover, c1, c2, lhs, rhs, invalid, b);
    }
    add_diff_base_monomials(cover, c1, c2, lhs, rhs, invalid, b)
}

fn add_same_base_monomials(
    cover: &mut Cover,
    c1: Q,
    c2: Q,
    lhs: Exp,
    rhs: Exp,
    invalid: bool,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let delta = alg_binary(cover, op::SUB, &lhs.scale_exp, &rhs.scale_exp, b)?;
    if let Some(d_const) = alg_constant_value(&delta, b)? {
        let Some(d_int) = d_const.integer() else {
            return Ok(None);
        };
        let Some(shift) = rat_pow_checked(&lhs.scale_base, d_int, b)? else {
            return Ok(None);
        };
        alg_domain_cuts(cover, &lhs.scale_exp, b)?;
        let sum_c = c1.mul(&shift, b)?.add(&c2, b)?;
        return Ok(Some(
            Exp {
                scale_base: rhs.scale_base,
                scale_exp: rhs.scale_exp,
                ratio_base: Q::one(),
                ratio_exp: Box::new(zero_alg()),
                num: Poly::constant(sum_c),
                den: Poly::one(),
                guards: Vec::new(),
                invalid,
            }
            .normalize(cover, b)?,
        ));
    }
    if !is_exp_operand(&delta) {
        return Ok(None);
    }
    Ok(Some(
        Exp {
            scale_base: rhs.scale_base.clone(),
            scale_exp: rhs.scale_exp,
            ratio_base: lhs.scale_base,
            ratio_exp: Box::new(delta),
            num: Poly::from_coefficients(vec![c2, c1]),
            den: Poly::one(),
            guards: Vec::new(),
            invalid,
        }
        .normalize(cover, b)?,
    ))
}

fn add_diff_base_monomials(
    cover: &mut Cover,
    c1: Q,
    c2: Q,
    lhs: Exp,
    rhs: Exp,
    invalid: bool,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let Some((alpha, beta)) = affine_relation(cover, &lhs.scale_exp, &rhs.scale_exp, b)? else {
        return Ok(None);
    };
    let Some((u, v, beta_int)) = parse_affine_align(&alpha, &beta) else {
        return add_diff_base_rat_shift(cover, c1, c2, lhs, rhs, &alpha, &beta, invalid, b);
    };
    let (Some(s1), Some(s2), Some(cb)) = (
        rat_pow_checked(&lhs.scale_base, i64::from(v), b)?,
        rat_pow_checked(&rhs.scale_base, u, b)?,
        rat_pow_checked(&rhs.scale_base, beta_int, b)?,
    ) else {
        return Ok(None);
    };
    alg_domain_cuts(cover, &rhs.scale_exp, b)?;
    let common_exp = alg_scale(cover, &lhs.scale_exp, &Q::ratio(1, i64::from(v))?, b)?;
    let c2_eff = c2.mul(&cb, b)?;
    build_diff_base_sum(cover, c1, c2_eff, s1, s2, common_exp, invalid, b)
}

#[allow(clippy::too_many_arguments)]
fn build_diff_base_sum(
    cover: &mut Cover,
    c1: Q,
    c2_eff: Q,
    s1: Q,
    s2: Q,
    common_exp: Item,
    invalid: bool,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    let rho = s1.div(&s2, b)?;
    if rho.is_one() {
        let Some((prim, k)) = primitive_base(&s2, b)? else {
            return Ok(None);
        };
        return Ok(Some(
            Exp {
                scale_base: prim,
                scale_exp: Box::new(alg_scale(cover, &common_exp, &Q::from(k), b)?),
                ratio_base: Q::one(),
                ratio_exp: Box::new(zero_alg()),
                num: Poly::constant(c1.add(&c2_eff, b)?),
                den: Poly::one(),
                guards: Vec::new(),
                invalid,
            }
            .normalize(cover, b)?,
        ));
    }
    let Some((prim_rho, k_rho)) = primitive_base(&rho, b)? else {
        return Ok(None);
    };
    if k_rho.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) {
        return Ok(None);
    }
    let (out_scale, num) = if k_rho > 0 {
        let mut cs = vec![Q::zero(); k_rho as usize + 1];
        cs[0] = c2_eff;
        cs[k_rho as usize] = c1;
        (s2, Poly::from_coefficients(cs))
    } else {
        let mag = k_rho.unsigned_abs() as usize;
        let mut cs = vec![Q::zero(); mag + 1];
        cs[0] = c1;
        cs[mag] = c2_eff;
        (s1, Poly::from_coefficients(cs))
    };
    let mut out = Exp {
        scale_base: out_scale,
        scale_exp: Box::new(copy_alg(&common_exp, b)?),
        ratio_base: prim_rho,
        ratio_exp: Box::new(common_exp),
        num,
        den: Poly::one(),
        guards: Vec::new(),
        invalid,
    };
    if !out.normalize_scale(cover, b)? {
        return Ok(None);
    }
    Ok(Some(out.normalize(cover, b)?))
}

fn combine_general_mul_div(
    cover: &mut Cover,
    name: &str,
    mut lhs: Exp,
    mut rhs: Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    if !align_ratios(cover, &mut lhs, &mut rhs, b)? {
        return Ok(None);
    }
    let make_scale = |e: &Exp, b: &mut Budget| -> Result<Exp> {
        Ok(Exp {
            scale_base: e.scale_base.clone(),
            scale_exp: Box::new(copy_alg(&e.scale_exp, b)?),
            ratio_base: Q::one(),
            ratio_exp: Box::new(zero_alg()),
            num: Poly::one(),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: false,
        })
    };
    let (m1, m2) = (make_scale(&lhs, b)?, make_scale(&rhs, b)?);
    let Some(scale_out) = combine_monomial_mul_div(cover, name, m1, m2, b)? else {
        return Ok(None);
    };
    lhs.scale_base = scale_out.scale_base;
    lhs.scale_exp = scale_out.scale_exp;
    lhs.invalid |= rhs.invalid || scale_out.invalid;
    for g in rhs.guards {
        if !push_guard(&mut lhs.guards, &g, b)? {
            lhs.invalid = true;
        }
    }
    let c_scale = scale_out.num.coefficient(0);
    let cap = MAX_EXP_DEG.saturating_mul(2);
    let (dn1, dd1) = (lhs.num.degree().unwrap_or(0), lhs.den.degree().unwrap_or(0));
    let (dn2, dd2) = (rhs.num.degree().unwrap_or(0), rhs.den.degree().unwrap_or(0));
    if name == op::DIV {
        if dn1 + dd2 > cap || dd1 + dn2 > cap {
            return Ok(None);
        }
        if rhs.num.is_zero() || !push_guard(&mut lhs.guards, &rhs.den, b)? {
            lhs.invalid = true;
        }
        lhs.num = lhs.num.mul(&rhs.den, b)?.scale(&c_scale, b)?;
        lhs.den = lhs.den.mul(&rhs.num, b)?;
    } else {
        if dn1 + dn2 > cap || dd1 + dd2 > cap {
            return Ok(None);
        }
        lhs.num = lhs.num.mul(&rhs.num, b)?.scale(&c_scale, b)?;
        lhs.den = lhs.den.mul(&rhs.den, b)?;
    }
    Ok(Some(lhs.normalize(cover, b)?))
}

fn combine_general_add_sub(
    cover: &mut Cover,
    name: &str,
    lhs: &mut Exp,
    rhs: &mut Exp,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    if !align_ratios(cover, lhs, rhs, b)? {
        return Ok(None);
    }
    if !align_scales_for_add(cover, lhs, rhs, b)? {
        return Ok(None);
    }
    lhs.invalid |= rhs.invalid;
    for g in &rhs.guards {
        if !push_guard(&mut lhs.guards, g, b)? {
            lhs.invalid = true;
        }
    }
    let cap = MAX_EXP_DEG.saturating_mul(2);
    let (dn1, dd1) = (lhs.num.degree().unwrap_or(0), lhs.den.degree().unwrap_or(0));
    let (dn2, dd2) = (rhs.num.degree().unwrap_or(0), rhs.den.degree().unwrap_or(0));
    if (dn1 + dd2).max(dn2 + dd1) > cap || dd1 + dd2 > cap {
        return Ok(None);
    }
    let ad = lhs.num.mul(&rhs.den, b)?;
    let bc = rhs.num.mul(&lhs.den, b)?;
    lhs.num = if name == op::SUB {
        ad.sub(&bc, b)?
    } else {
        ad.add(&bc, b)?
    };
    lhs.den = lhs.den.mul(&rhs.den, b)?;
    Ok(Some(lhs.duplicate(b)?.normalize(cover, b)?))
}
