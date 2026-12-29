//! Ratio and scale alignment helpers for `Exp` in `math-algebra`.
use super::super::{Budget, Cover, Error, Poly, Q, Result};
use super::Exp;
use super::alg::{
    affine_relation, alg_binary, alg_domain_cuts, alg_scale, copy_alg, poly_is_const_zero_item,
    zero_alg,
};
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, MAX_SHIFT, exact_log_int, parse_affine_align, rat_pow_checked,
    subst_monomial, unit_monomial,
};
use math_kernel::op;

pub(super) fn absorb_scale_into_ratio(
    cover: &mut Cover,
    e: &mut Exp,
    b: &mut Budget,
) -> Result<Option<u32>> {
    if e.scale_base.is_one() || poly_is_const_zero_item(&e.scale_exp, b)? {
        alg_domain_cuts(cover, &e.scale_exp, b)?;
        e.scale_base = Q::one();
        *e.scale_exp = zero_alg();
        return Ok(Some(1));
    }
    if e.ratio_base.is_one() {
        return Ok(None);
    }
    let Some(k) = exact_log_int(&e.scale_base, &e.ratio_base, b)? else {
        return Ok(None);
    };
    let Some((alpha, beta)) = affine_relation(cover, &e.ratio_exp, &e.scale_exp, b)? else {
        return Ok(None);
    };
    let prod_alpha = alpha.mul(&Q::from(k), b)?;
    let prod_beta = beta.mul(&Q::from(k), b)?;
    let Some((u, v, beta_int)) = parse_affine_align(&prod_alpha, &prod_beta) else {
        return Ok(None);
    };
    let Some(c_shift) = rat_pow_checked(&e.ratio_base, beta_int, b)? else {
        return Ok(None);
    };
    alg_domain_cuts(cover, &e.scale_exp, b)?;
    if v > 1 {
        rescale_ratio(cover, e, v, b)?;
    }
    let mag = u.unsigned_abs() as usize;
    if u > 0 {
        e.num = e.num.mul(&unit_monomial(mag), b)?.scale(&c_shift, b)?;
    } else {
        e.num = e.num.scale(&c_shift, b)?;
        e.den = e.den.mul(&unit_monomial(mag), b)?;
    }
    e.scale_base = Q::one();
    *e.scale_exp = zero_alg();
    Ok(Some(v))
}

pub(super) fn rescale_ratio(cover: &mut Cover, e: &mut Exp, v: u32, b: &mut Budget) -> Result<()> {
    let vi = v as i32;
    let (Some((n, _)), Some((d, _))) = (
        subst_monomial(&e.num, &Q::one(), vi, b)?,
        subst_monomial(&e.den, &Q::one(), vi, b)?,
    ) else {
        return Err(Error::Unsupported("exponential rescale degree limit"));
    };
    let mut gs = Vec::with_capacity(e.guards.len());
    for g in &e.guards {
        let Some((gp, _)) = subst_monomial(g, &Q::one(), vi, b)? else {
            return Err(Error::Unsupported("exponential rescale degree limit"));
        };
        gs.push(gp);
    }
    e.num = n;
    e.den = d;
    e.guards = gs;
    *e.ratio_exp = alg_scale(cover, &e.ratio_exp, &Q::ratio(1, i64::from(v))?, b)?;
    Ok(())
}

pub(super) fn align_ratios(
    cover: &mut Cover,
    lhs: &mut Exp,
    rhs: &mut Exp,
    b: &mut Budget,
) -> Result<bool> {
    if lhs.ratio_base.is_one() {
        alg_domain_cuts(cover, &lhs.ratio_exp, b)?;
        lhs.ratio_base = rhs.ratio_base.clone();
        *lhs.ratio_exp = copy_alg(&rhs.ratio_exp, b)?;
        return Ok(true);
    }
    if rhs.ratio_base.is_one() {
        alg_domain_cuts(cover, &rhs.ratio_exp, b)?;
        rhs.ratio_base = lhs.ratio_base.clone();
        *rhs.ratio_exp = copy_alg(&lhs.ratio_exp, b)?;
        return Ok(true);
    }
    if lhs.ratio_base != rhs.ratio_base {
        return Ok(false);
    }
    let Some((alpha, beta)) = affine_relation(cover, &lhs.ratio_exp, &rhs.ratio_exp, b)? else {
        return Ok(false);
    };
    let Some((u, v, beta_int)) = parse_affine_align(&alpha, &beta) else {
        return Ok(false);
    };
    let Some(c_r) = rat_pow_checked(&rhs.ratio_base, beta_int, b)? else {
        return Ok(false);
    };
    alg_domain_cuts(cover, &rhs.ratio_exp, b)?;
    if v > 1 {
        rescale_ratio(cover, lhs, v, b)?;
    }
    apply_ratio_subst(lhs, rhs, &c_r, u as i32, b)
}

fn apply_ratio_subst(lhs: &Exp, rhs: &mut Exp, c_r: &Q, ui: i32, b: &mut Budget) -> Result<bool> {
    let (Some((rn, sn)), Some((rd, sd))) = (
        subst_monomial(&rhs.num, c_r, ui, b)?,
        subst_monomial(&rhs.den, c_r, ui, b)?,
    ) else {
        return Ok(false);
    };
    let mut gs = Vec::with_capacity(rhs.guards.len());
    for g in &rhs.guards {
        let Some((gp, _)) = subst_monomial(g, c_r, ui, b)? else {
            return Ok(false);
        };
        gs.push(gp);
    }
    let diff = sn - sd;
    rhs.num = if diff > 0 {
        rn.mul(&unit_monomial(diff as usize), b)?
    } else {
        rn
    };
    rhs.den = if diff < 0 {
        rd.mul(&unit_monomial((-diff) as usize), b)?
    } else {
        rd
    };
    rhs.guards = gs;
    *rhs.ratio_exp = copy_alg(&lhs.ratio_exp, b)?;
    Ok(true)
}

pub(super) fn align_scales_for_add(
    cover: &mut Cover,
    lhs: &mut Exp,
    rhs: &mut Exp,
    b: &mut Budget,
) -> Result<bool> {
    if lhs.num.is_zero() {
        alg_domain_cuts(cover, &lhs.scale_exp, b)?;
        lhs.scale_base = rhs.scale_base.clone();
        *lhs.scale_exp = copy_alg(&rhs.scale_exp, b)?;
        return Ok(true);
    }
    if rhs.num.is_zero() {
        alg_domain_cuts(cover, &rhs.scale_exp, b)?;
        rhs.scale_base = lhs.scale_base.clone();
        *rhs.scale_exp = copy_alg(&lhs.scale_exp, b)?;
        return Ok(true);
    }
    if lhs.scale_base.is_one() && rhs.scale_base.is_one() {
        return Ok(true);
    }
    if lhs.scale_base == rhs.scale_base
        && let Ok(diff) = alg_binary(cover, op::SUB, &lhs.scale_exp, &rhs.scale_exp, b)
        && poly_is_const_zero_item(&diff, b)?
    {
        alg_domain_cuts(cover, &rhs.scale_exp, b)?;
        return Ok(true);
    }
    if rhs.scale_base.is_one()
        && let Some(v) = absorb_scale_into_ratio(cover, lhs, b)?
    {
        if v > 1 {
            rescale_ratio(cover, rhs, v, b)?;
        }
        return Ok(true);
    }
    if lhs.scale_base.is_one()
        && let Some(v) = absorb_scale_into_ratio(cover, rhs, b)?
    {
        if v > 1 {
            rescale_ratio(cover, lhs, v, b)?;
        }
        return Ok(true);
    }
    if lhs.ratio_base.is_one() || rhs.scale_base.is_one() || lhs.scale_base.is_one() {
        return Ok(false);
    }
    if align_scale_diff(cover, lhs, rhs, b)? {
        return Ok(true);
    }
    align_homogeneous_scales(cover, lhs, rhs, b)
}

fn scale_diff_fits(lhs: &Exp, rhs: &Exp, v: usize, mag: usize, u_pos: bool) -> bool {
    let fits_scaled = |p: &Poly, extra: usize| {
        p.degree()
            .unwrap_or(0)
            .checked_mul(v)
            .and_then(|d| d.checked_add(extra))
            .is_some_and(|d| d <= MAX_EXP_DEG)
    };
    let check_all = |e: &Exp, num_extra: usize, den_extra: usize| {
        fits_scaled(&e.num, num_extra)
            && fits_scaled(&e.den, den_extra)
            && e.guards.iter().all(|g| fits_scaled(g, 0))
    };
    check_all(lhs, 0, 0)
        && check_all(
            rhs,
            if u_pos { mag } else { 0 },
            if u_pos { 0 } else { mag },
        )
}

fn align_scale_diff(
    cover: &mut Cover,
    lhs: &mut Exp,
    rhs: &mut Exp,
    b: &mut Budget,
) -> Result<bool> {
    if lhs.scale_base != rhs.scale_base || lhs.ratio_base != rhs.ratio_base {
        return Ok(false);
    }
    let Some(k) = exact_log_int(&lhs.scale_base, &lhs.ratio_base, b)? else {
        return Ok(false);
    };
    let Ok(diff) = alg_binary(cover, op::SUB, &rhs.scale_exp, &lhs.scale_exp, b) else {
        return Ok(false);
    };
    let Some((alpha, beta)) = affine_relation(cover, &lhs.ratio_exp, &diff, b)? else {
        return Ok(false);
    };
    let prod_alpha = alpha.mul(&Q::from(k), b)?;
    let prod_beta = beta.mul(&Q::from(k), b)?;
    let Some((u, v, beta_int)) = parse_affine_align(&prod_alpha, &prod_beta) else {
        return Ok(false);
    };
    if u == 0 || beta_int.unsigned_abs() > MAX_SHIFT as u64 {
        return Ok(false);
    }
    let mag = u.unsigned_abs() as usize;
    if !scale_diff_fits(lhs, rhs, v as usize, mag, u > 0) {
        return Ok(false);
    }
    let Some(c_shift) = rat_pow_checked(&lhs.ratio_base, beta_int, b)? else {
        return Ok(false);
    };
    alg_domain_cuts(cover, &lhs.scale_exp, b)?;
    alg_domain_cuts(cover, &rhs.scale_exp, b)?;
    if v > 1 {
        rescale_ratio(cover, lhs, v, b)?;
        rescale_ratio(cover, rhs, v, b)?;
    }
    rhs.num = rhs.num.scale(&c_shift, b)?;
    if u > 0 {
        rhs.num = rhs.num.mul(&unit_monomial(mag), b)?;
    } else {
        rhs.den = rhs.den.mul(&unit_monomial(mag), b)?;
    }
    *rhs.scale_exp = copy_alg(&lhs.scale_exp, b)?;
    Ok(true)
}

fn align_homogeneous_scales(
    cover: &mut Cover,
    lhs: &mut Exp,
    rhs: &mut Exp,
    b: &mut Budget,
) -> Result<bool> {
    let (Some((a1, b1)), Some((a2, b2))) = (
        affine_relation(cover, &lhs.ratio_exp, &lhs.scale_exp, b)?,
        affine_relation(cover, &lhs.ratio_exp, &rhs.scale_exp, b)?,
    ) else {
        return Ok(false);
    };
    let (Some(b1i), Some(b2i)) = (b1.integer(), b2.integer()) else {
        return Ok(false);
    };
    let (Some((u1, v1)), Some((u2, v2))) = (a1.exponent(), a2.exponent()) else {
        return Ok(false);
    };
    if v1 != 1 || v2 != 1 {
        return Ok(false);
    }
    let (Some(s1), Some(s2), Some(c1), Some(c2)) = (
        rat_pow_checked(&lhs.scale_base, u1, b)?,
        rat_pow_checked(&rhs.scale_base, u2, b)?,
        rat_pow_checked(&lhs.scale_base, b1i, b)?,
        rat_pow_checked(&rhs.scale_base, b2i, b)?,
    ) else {
        return Ok(false);
    };
    lhs.num = lhs.num.scale(&c1, b)?;
    rhs.num = rhs.num.scale(&c2, b)?;
    let rho = s1.div(&s2, b)?;
    let Some(k) = exact_log_int(&rho, &lhs.ratio_base, b)? else {
        return Ok(false);
    };
    if k.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) {
        return Ok(false);
    }
    if k >= 0 {
        lhs.num = lhs.num.mul(&unit_monomial(k as usize), b)?;
        lhs.scale_base = s2;
    } else {
        rhs.num = rhs.num.mul(&unit_monomial(k.unsigned_abs() as usize), b)?;
        lhs.scale_base = s1;
    }
    alg_domain_cuts(cover, &lhs.scale_exp, b)?;
    alg_domain_cuts(cover, &rhs.scale_exp, b)?;
    *lhs.scale_exp = copy_alg(&lhs.ratio_exp, b)?;
    if !lhs.normalize_scale(cover, b)? {
        return Ok(false);
    }
    rhs.scale_base = lhs.scale_base.clone();
    *rhs.scale_exp = copy_alg(&lhs.scale_exp, b)?;
    Ok(true)
}

fn parse_rat_shift_params(alpha: &Q, beta: &Q) -> Option<(i64, u32, i64, u32)> {
    let ((u, v), (p, q)) = (alpha.exponent()?, beta.exponent()?);
    (q > 1
        && v > 0
        && q <= MAX_ALIGN_SCALE
        && v <= MAX_ALIGN_SCALE
        && u.unsigned_abs() <= u64::from(MAX_ALIGN_SCALE)
        && p.unsigned_abs() <= (MAX_SHIFT as u64).saturating_mul(u64::from(q)))
    .then_some((u, v, p, q))
}

fn is_simple_mono(e: &Exp) -> bool {
    e.guards.is_empty()
        && e.num.is_constant()
        && e.den.is_constant()
        && !e.den.coefficient(0).is_zero()
}

/// Combines `c1 * s1^{f1} + c2 * s2^{f2}` when `f2 = (u/v) f1 + p/q` with `q > 1`
/// and `|c2/c1|^q * s2^p` is an exact integer power of `primitive(s2^u / s1^v)`.
#[allow(clippy::too_many_arguments)]
pub(super) fn add_diff_base_rat_shift(
    cover: &mut Cover,
    c1: Q,
    c2: Q,
    lhs: Exp,
    rhs: Exp,
    alpha: &Q,
    beta: &Q,
    invalid: bool,
    b: &mut Budget,
) -> Result<Option<Exp>> {
    if c1.is_zero() || c2.is_zero() || !is_simple_mono(&lhs) || !is_simple_mono(&rhs) {
        return Ok(None);
    }
    let Some((u, v, p, q)) = parse_rat_shift_params(alpha, beta) else {
        return Ok(None);
    };
    let (Some(s1), Some(s2), Some(s2p)) = (
        rat_pow_checked(&lhs.scale_base, i64::from(v), b)?,
        rat_pow_checked(&rhs.scale_base, u, b)?,
        rat_pow_checked(&rhs.scale_base, p, b)?,
    ) else {
        return Ok(None);
    };
    let Some((prim_rho, k_rho)) = super::poly::primitive_base(&s2.div(&s1, b)?, b)? else {
        return Ok(None);
    };
    if k_rho.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) {
        return Ok(None);
    }
    let Some(rc_q) = rat_pow_checked(&c2.div(&c1, b)?.abs(), i64::from(q), b)? else {
        return Ok(None);
    };
    let Some(k_r) = exact_log_int(&rc_q.mul(&s2p, b)?, &prim_rho, b)? else {
        return Ok(None);
    };
    alg_domain_cuts(cover, &rhs.scale_exp, b)?;
    let e_val = alg_scale(cover, &lhs.scale_exp, &Q::ratio(1, i64::from(v))?, b)?;
    let scaled_e = alg_scale(cover, &e_val, &Q::from(k_rho), b)?;
    let ratio_exp = super::alg::alg_add_const(cover, &scaled_e, &Q::ratio(k_r, i64::from(q))?, b)?;
    let coeff_t = if c2.sign().is_gt() {
        c1.abs()
    } else {
        c1.abs().neg()
    };
    let mut out = Exp {
        scale_base: s1,
        scale_exp: Box::new(e_val),
        ratio_base: prim_rho,
        ratio_exp: Box::new(ratio_exp),
        num: Poly::from_coefficients(vec![c1, coeff_t]),
        den: Poly::one(),
        guards: Vec::new(),
        invalid,
    };
    if !out.normalize_scale(cover, b)? {
        return Ok(None);
    }
    Ok(Some(out.normalize(cover, b)?))
}
