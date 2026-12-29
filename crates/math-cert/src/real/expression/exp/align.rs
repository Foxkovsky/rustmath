//! Independent ratio and scale alignment helpers for `Exp` in `math-cert`.
use super::super::{CertError, Meter, Op, Q, Result, SignDomain};
use super::Exp;
use super::alg::{
    affine_relation, alg_binary, alg_defined_mask, alg_scale, copy_alg, intersect_valid,
    is_identically_zero, zero_alg,
};
use super::poly::{
    MAX_ALIGN_SCALE, MAX_EXP_DEG, MAX_SHIFT, exact_log_int, parse_affine_align, poly_deg,
    rat_pow_checked, subst_monomial, unit_monomial,
};
use crate::poly_q;

pub(super) fn absorb_scale_into_ratio(
    e: &mut Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<u32>> {
    if e.scale_base == Q::one() || is_identically_zero(&e.scale_exp, line, m)? {
        let s_def = alg_defined_mask(&e.scale_exp, line, m)?;
        e.valid = intersect_valid(&e.valid, &s_def, m)?;
        e.scale_base = Q::one();
        *e.scale_exp = zero_alg(line);
        return Ok(Some(1));
    }
    if e.ratio_base == Q::one() {
        return Ok(None);
    }
    let Some(k) = exact_log_int(&e.scale_base, &e.ratio_base, m)? else {
        return Ok(None);
    };
    let Some((alpha, beta)) = affine_relation(&e.ratio_exp, &e.scale_exp, line, m)? else {
        return Ok(None);
    };
    let bits = m.bits();
    let kq = Q::from_pair(k, 1, bits)?;
    let prod_alpha = alpha.checked_mul(&kq, bits)?;
    let prod_beta = beta.checked_mul(&kq, bits)?;
    let Some((u, v, beta_int)) = parse_affine_align(&prod_alpha, &prod_beta) else {
        return Ok(None);
    };
    let Some(c_shift) = rat_pow_checked(&e.ratio_base, beta_int, m)? else {
        return Ok(None);
    };
    let s_def = alg_defined_mask(&e.scale_exp, line, m)?;
    e.valid = intersect_valid(&e.valid, &s_def, m)?;
    if v > 1 {
        rescale_ratio(e, v, line, m)?;
    }
    let mag = u.unsigned_abs() as usize;
    if u > 0 {
        e.num = poly_q::poly_scale(&c_shift, &m.product(&e.num, &unit_monomial(mag))?, bits)?;
    } else {
        e.num = poly_q::poly_scale(&c_shift, &e.num, bits)?;
        e.den = m.product(&e.den, &unit_monomial(mag))?;
    }
    e.scale_base = Q::one();
    *e.scale_exp = zero_alg(line);
    Ok(Some(v))
}

pub(super) fn rescale_ratio(
    e: &mut Exp,
    v: u32,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<()> {
    let vi = v as i32;
    let (Some((n, _)), Some((d, _))) = (
        subst_monomial(&e.num, &Q::one(), vi, m)?,
        subst_monomial(&e.den, &Q::one(), vi, m)?,
    ) else {
        return Err(CertError::UnsupportedOperator);
    };
    let mut gs = Vec::with_capacity(e.guards.len());
    for g in &e.guards {
        let Some((gp, _)) = subst_monomial(g, &Q::one(), vi, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        gs.push(gp);
    }
    e.num = n;
    e.den = d;
    e.guards = gs;
    let inv = Q::from_pair(1, i64::from(v), m.bits())?;
    *e.ratio_exp = alg_scale(&e.ratio_exp, &inv, line, m)?;
    Ok(())
}

pub(super) fn align_ratios(
    lhs: &mut Exp,
    rhs: &mut Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if lhs.ratio_base == Q::one() {
        let def = alg_defined_mask(&lhs.ratio_exp, line, m)?;
        lhs.valid = intersect_valid(&lhs.valid, &def, m)?;
        lhs.ratio_base = rhs.ratio_base.clone();
        *lhs.ratio_exp = copy_alg(&rhs.ratio_exp, m)?;
        return Ok(true);
    }
    if rhs.ratio_base == Q::one() {
        let def = alg_defined_mask(&rhs.ratio_exp, line, m)?;
        rhs.valid = intersect_valid(&rhs.valid, &def, m)?;
        rhs.ratio_base = lhs.ratio_base.clone();
        *rhs.ratio_exp = copy_alg(&lhs.ratio_exp, m)?;
        return Ok(true);
    }
    if lhs.ratio_base != rhs.ratio_base {
        return Ok(false);
    }
    let Some((alpha, beta)) = affine_relation(&lhs.ratio_exp, &rhs.ratio_exp, line, m)? else {
        return Ok(false);
    };
    let Some((u, v, beta_int)) = parse_affine_align(&alpha, &beta) else {
        return Ok(false);
    };
    let Some(c_r) = rat_pow_checked(&rhs.ratio_base, beta_int, m)? else {
        return Ok(false);
    };
    let r_def = alg_defined_mask(&rhs.ratio_exp, line, m)?;
    rhs.valid = intersect_valid(&rhs.valid, &r_def, m)?;
    if v > 1 {
        rescale_ratio(lhs, v, line, m)?;
    }
    apply_ratio_subst(lhs, rhs, &c_r, u as i32, m)
}

fn apply_ratio_subst(
    lhs: &Exp,
    rhs: &mut Exp,
    c_r: &Q,
    ui: i32,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let (Some((rn, sn)), Some((rd, sd))) = (
        subst_monomial(&rhs.num, c_r, ui, m)?,
        subst_monomial(&rhs.den, c_r, ui, m)?,
    ) else {
        return Ok(false);
    };
    let mut gs = Vec::with_capacity(rhs.guards.len());
    for g in &rhs.guards {
        let Some((gp, _)) = subst_monomial(g, c_r, ui, m)? else {
            return Ok(false);
        };
        gs.push(gp);
    }
    let diff = sn - sd;
    rhs.num = if diff > 0 {
        m.product(&rn, &unit_monomial(diff as usize))?
    } else {
        rn
    };
    rhs.den = if diff < 0 {
        m.product(&rd, &unit_monomial((-diff) as usize))?
    } else {
        rd
    };
    rhs.guards = gs;
    *rhs.ratio_exp = copy_alg(&lhs.ratio_exp, m)?;
    Ok(true)
}

pub(super) fn align_scales_for_add(
    lhs: &mut Exp,
    rhs: &mut Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if lhs.num.is_empty() {
        let def = alg_defined_mask(&lhs.scale_exp, line, m)?;
        lhs.valid = intersect_valid(&lhs.valid, &def, m)?;
        lhs.scale_base = rhs.scale_base.clone();
        *lhs.scale_exp = copy_alg(&rhs.scale_exp, m)?;
        return Ok(true);
    }
    if rhs.num.is_empty() {
        let def = alg_defined_mask(&rhs.scale_exp, line, m)?;
        rhs.valid = intersect_valid(&rhs.valid, &def, m)?;
        rhs.scale_base = lhs.scale_base.clone();
        *rhs.scale_exp = copy_alg(&lhs.scale_exp, m)?;
        return Ok(true);
    }
    if lhs.scale_base == Q::one() && rhs.scale_base == Q::one() {
        return Ok(true);
    }
    if lhs.scale_base == rhs.scale_base
        && let Ok(diff) = alg_binary(Op::Subtract, &lhs.scale_exp, &rhs.scale_exp, line, m)
        && is_identically_zero(&diff, line, m)?
    {
        let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
        rhs.valid = intersect_valid(&rhs.valid, &r_def, m)?;
        return Ok(true);
    }
    if rhs.scale_base == Q::one()
        && let Some(v) = absorb_scale_into_ratio(lhs, line, m)?
    {
        if v > 1 {
            rescale_ratio(rhs, v, line, m)?;
        }
        return Ok(true);
    }
    if lhs.scale_base == Q::one()
        && let Some(v) = absorb_scale_into_ratio(rhs, line, m)?
    {
        if v > 1 {
            rescale_ratio(lhs, v, line, m)?;
        }
        return Ok(true);
    }
    if lhs.ratio_base == Q::one() || rhs.scale_base == Q::one() || lhs.scale_base == Q::one() {
        return Ok(false);
    }
    if align_scale_diff(lhs, rhs, line, m)? {
        return Ok(true);
    }
    align_homogeneous_scales(lhs, rhs, line, m)
}

fn scale_diff_fits(lhs: &Exp, rhs: &Exp, v: usize, mag: usize, u_pos: bool) -> bool {
    let fits_scaled = |p: &[Q], extra: usize| {
        poly_deg(p)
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
    lhs: &mut Exp,
    rhs: &mut Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if lhs.scale_base != rhs.scale_base || lhs.ratio_base != rhs.ratio_base {
        return Ok(false);
    }
    let Some(k) = exact_log_int(&lhs.scale_base, &lhs.ratio_base, m)? else {
        return Ok(false);
    };
    let Ok(diff) = alg_binary(Op::Subtract, &rhs.scale_exp, &lhs.scale_exp, line, m) else {
        return Ok(false);
    };
    let Some((alpha, beta)) = affine_relation(&lhs.ratio_exp, &diff, line, m)? else {
        return Ok(false);
    };
    let bits = m.bits();
    let kq = Q::from_pair(k, 1, bits)?;
    let prod_alpha = alpha.checked_mul(&kq, bits)?;
    let prod_beta = beta.checked_mul(&kq, bits)?;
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
    let Some(c_shift) = rat_pow_checked(&lhs.ratio_base, beta_int, m)? else {
        return Ok(false);
    };
    let l_def = alg_defined_mask(&lhs.scale_exp, line, m)?;
    let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
    lhs.valid = intersect_valid(&lhs.valid, &l_def, m)?;
    rhs.valid = intersect_valid(&rhs.valid, &r_def, m)?;
    if v > 1 {
        rescale_ratio(lhs, v, line, m)?;
        rescale_ratio(rhs, v, line, m)?;
    }
    rhs.num = poly_q::poly_scale(&c_shift, &rhs.num, bits)?;
    if u > 0 {
        rhs.num = m.product(&rhs.num, &unit_monomial(mag))?;
    } else {
        rhs.den = m.product(&rhs.den, &unit_monomial(mag))?;
    }
    *rhs.scale_exp = copy_alg(&lhs.scale_exp, m)?;
    Ok(true)
}

fn align_homogeneous_scales(
    lhs: &mut Exp,
    rhs: &mut Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let (Some((a1, b1)), Some((a2, b2))) = (
        affine_relation(&lhs.ratio_exp, &lhs.scale_exp, line, m)?,
        affine_relation(&lhs.ratio_exp, &rhs.scale_exp, line, m)?,
    ) else {
        return Ok(false);
    };
    let (Ok((b1i, b1d)), Ok((b2i, b2d))) = (b1.exponent(), b2.exponent()) else {
        return Ok(false);
    };
    if b1d != 1 || b2d != 1 {
        return Ok(false);
    }
    let (Ok((u1, v1)), Ok((u2, v2))) = (a1.exponent(), a2.exponent()) else {
        return Ok(false);
    };
    if v1 != 1 || v2 != 1 {
        return Ok(false);
    }
    let (Some(s1), Some(s2), Some(c1), Some(c2)) = (
        rat_pow_checked(&lhs.scale_base, u1, m)?,
        rat_pow_checked(&rhs.scale_base, u2, m)?,
        rat_pow_checked(&lhs.scale_base, b1i, m)?,
        rat_pow_checked(&rhs.scale_base, b2i, m)?,
    ) else {
        return Ok(false);
    };
    let bits = m.bits();
    lhs.num = poly_q::poly_scale(&c1, &lhs.num, bits)?;
    rhs.num = poly_q::poly_scale(&c2, &rhs.num, bits)?;
    let rho = s1.checked_div(&s2, bits)?;
    let Some(k) = exact_log_int(&rho, &lhs.ratio_base, m)? else {
        return Ok(false);
    };
    if k.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) {
        return Ok(false);
    }
    if k >= 0 {
        lhs.num = m.product(&lhs.num, &unit_monomial(k as usize))?;
        lhs.scale_base = s2;
    } else {
        rhs.num = m.product(&rhs.num, &unit_monomial(k.unsigned_abs() as usize))?;
        lhs.scale_base = s1;
    }
    let l_def = alg_defined_mask(&lhs.scale_exp, line, m)?;
    let r_def = alg_defined_mask(&rhs.scale_exp, line, m)?;
    lhs.valid = intersect_valid(&lhs.valid, &l_def, m)?;
    rhs.valid = intersect_valid(&rhs.valid, &r_def, m)?;
    *lhs.scale_exp = copy_alg(&lhs.ratio_exp, m)?;
    if !lhs.normalize_scale(line, m)? {
        return Ok(false);
    }
    rhs.scale_base = lhs.scale_base.clone();
    *rhs.scale_exp = copy_alg(&lhs.scale_exp, m)?;
    Ok(true)
}

fn parse_rat_shift_params(alpha: &Q, beta: &Q) -> Option<(i64, u32, i64, u32)> {
    let ((u, v), (p, q)) = (alpha.exponent().ok()?, beta.exponent().ok()?);
    (q > 1
        && v > 0
        && q <= MAX_ALIGN_SCALE
        && v <= MAX_ALIGN_SCALE
        && u.unsigned_abs() <= u64::from(MAX_ALIGN_SCALE)
        && p.unsigned_abs() <= (MAX_SHIFT as u64).saturating_mul(u64::from(q)))
    .then_some((u, v, p, q))
}

fn is_simple_mono(e: &Exp) -> bool {
    e.guards.is_empty() && e.num.len() == 1 && e.den.len() == 1 && !e.den[0].is_zero()
}

fn reduced_rat_shift(k_r: i64, q: u32, bits: u64) -> Result<Q> {
    let g = i64::try_from(malachite_base::num::arithmetic::traits::Gcd::gcd(
        k_r.unsigned_abs(),
        u64::from(q),
    ))
    .unwrap_or(1);
    Q::from_pair(k_r / g, i64::from(q) / g, bits)
}

/// Combines `c1 * s1^{f1} + c2 * s2^{f2}` when `f2 = (u/v) f1 + p/q` with `q > 1`
/// and `|c2/c1|^q * s2^p` is an exact integer power of `primitive(s2^u / s1^v)`.
#[allow(clippy::too_many_arguments)]
pub(super) fn add_diff_base_rat_shift(
    c1: Q,
    c2: Q,
    lhs: Exp,
    rhs: Exp,
    alpha: &Q,
    beta: &Q,
    valid: Vec<bool>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Exp>> {
    if c1.is_zero() || c2.is_zero() || !is_simple_mono(&lhs) || !is_simple_mono(&rhs) {
        return Ok(None);
    }
    let Some((u, v, p, q)) = parse_rat_shift_params(alpha, beta) else {
        return Ok(None);
    };
    let (Some(s1), Some(s2), Some(s2p)) = (
        rat_pow_checked(&lhs.scale_base, i64::from(v), m)?,
        rat_pow_checked(&rhs.scale_base, u, m)?,
        rat_pow_checked(&rhs.scale_base, p, m)?,
    ) else {
        return Ok(None);
    };
    let bits = m.bits();
    let Some((prim_rho, k_rho)) = super::poly::primitive_base(&s2.checked_div(&s1, bits)?, m)?
    else {
        return Ok(None);
    };
    if k_rho.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) {
        return Ok(None);
    }
    let Some(rc_q) = rat_pow_checked(&c2.checked_div(&c1, bits)?.abs(), i64::from(q), m)? else {
        return Ok(None);
    };
    let Some(k_r) = exact_log_int(&rc_q.checked_mul(&s2p, bits)?, &prim_rho, m)? else {
        return Ok(None);
    };
    let valid = intersect_valid(&valid, &alg_defined_mask(&rhs.scale_exp, line, m)?, m)?;
    let e_val = alg_scale(
        &lhs.scale_exp,
        &Q::from_pair(1, i64::from(v), bits)?,
        line,
        m,
    )?;
    let scaled_e = alg_scale(&e_val, &Q::from_pair(k_rho, 1, bits)?, line, m)?;
    let ratio_exp =
        super::alg::alg_add_const(&scaled_e, &reduced_rat_shift(k_r, q, bits)?, line, m)?;
    let coeff_t = if c2.sign_i8() > 0 {
        c1.abs()
    } else {
        c1.abs().neg()
    };
    let mut out = Exp {
        scale_base: s1,
        scale_exp: Box::new(e_val),
        ratio_base: prim_rho,
        ratio_exp: Box::new(ratio_exp),
        num: vec![c1, coeff_t],
        den: vec![Q::one()],
        guards: Vec::new(),
        valid,
    };
    if !out.normalize_scale(line, m)? {
        return Ok(None);
    }
    Ok(Some(out.normalize(line, m)?))
}
