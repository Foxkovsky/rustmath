//! Universal logarithmic laws in `math-algebra`: surd-base logarithms (`LogBase::Surd`),
//! reciprocal base-argument alignment and reciprocal sums, and change-of-base quotients.
use super::super::exp::alg::{alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg};
use super::super::exp::factored::Factored;
use super::super::exp::poly::{primitive_base, rat_pow_checked};
use super::super::exp::surd_base::QuadBase;
use super::super::exp::surd_extract::{BaseExtract, extract_base, extract_const_in_field};
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Poly, Q, Result};
use super::align_base::{alg_quotient, apply_reciprocal_subst, match_power_pair};
use super::rat::{ConstBaseKind, LogBase, LogRat, classify_const_base};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

const MAX_SURD_LOG_POW: i64 = 6;
const MAX_SURD_LOG_DEN: u32 = 4;
const MAX_COB_POW: usize = 4;

fn surd_exact_log(qb: &QuadBase, item: &Item, b: &mut Budget) -> Result<Option<i64>> {
    if alg_constant_value(item, b)?.is_some_and(|c| c.is_one()) {
        return Ok(Some(0));
    }
    let Some((a, sb, d)) = extract_const_in_field(item, b)? else {
        return Ok(None);
    };
    if d != qb.d {
        return Ok(None);
    }
    for k in -MAX_SURD_LOG_POW..=MAX_SURD_LOG_POW {
        if k != 0 && qb.pow_int(k, b)? == Some((a.clone(), sb.clone())) {
            return Ok(Some(k));
        }
    }
    Ok(None)
}

fn read_surd_quad_base(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    raw_qb: QuadBase,
    p_ext: i64,
    q_ext: u32,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Some((qb, mult)) = raw_qb.canonicalize(b)? else {
        return Ok(None);
    };
    let Some(raw_p) = p_ext.checked_mul(mult).filter(|&p| p != 0) else {
        return Ok(None);
    };
    let g = raw_p.unsigned_abs().gcd(u64::from(q_ext));
    let pb = raw_p / i64::try_from(g).unwrap_or(1);
    let qb_den = q_ext / u32::try_from(g).unwrap_or(1);
    if let Some(k) = surd_exact_log(&qb, arg, b)? {
        let n = k
            .checked_mul(i64::from(qb_den))
            .ok_or(Error::Unsupported("surd log constant overflow"))?;
        let c = Item::Value(Form::PLAIN, Fraction::constant(Q::ratio(n, pb)?));
        return Ok(Some(cover.require(&c, &[arg, base_item], b)?));
    }
    let poly = Poly::from_coefficients(vec![Q::zero(), Q::ratio(i64::from(qb_den), pb)?]);
    Ok(Some(LogRat::atom(
        LogBase::Surd(qb),
        copy_alg(arg, b)?,
        poly,
        Poly::one(),
        Vec::new(),
    )))
}

pub(super) fn read_surd_base(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Some(ext) = extract_base(base_item, b)? else {
        return Ok(None);
    };
    match ext {
        BaseExtract::RatRoot(r, qr) => {
            let Some((prim, k)) = primitive_base(&r, b)? else {
                return Ok(None);
            };
            let g = k.unsigned_abs().gcd(u64::from(qr));
            let p = k / i64::try_from(g).unwrap_or(1);
            let q = qr / u32::try_from(g).unwrap_or(1);
            if let Some(res) = super::try_collapse_exp_arg(cover, arg, base_item, &prim, p, q, b)? {
                return Ok(Some(res));
            }
            let poly = Poly::from_coefficients(vec![Q::zero(), Q::ratio(i64::from(q), p)?]);
            Ok(Some(LogRat::atom(
                LogBase::Prim(prim),
                copy_alg(arg, b)?,
                poly,
                Poly::one(),
                Vec::new(),
            )))
        }
        BaseExtract::Surd(raw_qb, p_ext, q_ext) => {
            read_surd_quad_base(cover, arg, base_item, raw_qb, p_ext, q_ext, b)
        }
    }
}

pub(super) fn try_collapse_surd_merge(
    cover: &mut Cover,
    lr: LogRat,
    b: &mut Budget,
) -> Result<LogRat> {
    let LogBase::Surd(qb) = &lr.base else {
        return Ok(lr);
    };
    let Some((a1, c0)) = lr.linear_parts() else {
        return Ok(lr);
    };
    let Some(arg) = alg_quotient(cover, &lr.arg_num, &lr.arg_den, b)? else {
        return Ok(lr);
    };
    let Some(k) = surd_exact_log(qb, &arg, b)? else {
        return Ok(lr);
    };
    let val = c0.add(&a1.mul(&Q::from(k), b)?, b)?;
    lr.constant_like(val, b)
}

pub(super) fn emit_surd_level_cut(
    cover: &mut Cover,
    qb: &QuadBase,
    lhs: &Item,
    den_q: &Item,
    p: i64,
    q: u32,
    b: &mut Budget,
) -> Result<()> {
    if p.unsigned_abs() > MAX_SURD_LOG_POW as u64 || q > MAX_SURD_LOG_DEN {
        return Err(Error::Unsupported("surd-base log level limit"));
    }
    let Some((u, v)) = qb.pow_int(p, b)? else {
        return Err(Error::Unsupported("surd-base power overflow"));
    };
    let rad_d = cover.raise(&const_alg(Q::from(qb.d)), &Q::ratio(1, 2)?, b)?;
    let v_rad = alg_scale(cover, &rad_d, &v, b)?;
    let surd_item = alg_binary(cover, op::ADD, &const_alg(u), &v_rad, b)?;
    let ratio = alg_binary(cover, op::DIV, lhs, den_q, b)?;
    cover.compare(&ratio, &surd_item, b)
}

fn is_pure_t_poly(p: &Poly) -> bool {
    p.degree() == Some(1) && p.coefficient(0).is_zero() && !p.coefficient(1).is_zero()
}

pub(super) fn try_align_surd_or_recip(
    cover: &mut Cover,
    lhs: &mut LogRat,
    rhs: &mut LogRat,
    b: &mut Budget,
) -> Result<bool> {
    if let (LogBase::Surd(b1), LogBase::Surd(b2)) = (&lhs.base, &rhs.base) {
        let Some((b0, k1, k2)) = b1.align_bases(b2, b)? else {
            return Ok(false);
        };
        if k1 <= 0 || k2 <= 0 {
            return Ok(false);
        }
        let ok = lhs.apply_affine_subst(1, 0, k1 as u32, b)?
            && rhs.apply_affine_subst(1, 0, k2 as u32, b)?;
        if !ok {
            return Ok(false);
        }
        lhs.base = LogBase::Surd(b0.clone());
        rhs.base = LogBase::Surd(b0);
        return Ok(true);
    }
    let (LogBase::Prim(r1), LogBase::Prim(r2)) = (&lhs.base, &rhs.base) else {
        return Ok(false);
    };
    let has_zero_pole = lhs.den.degree().unwrap_or(0) > 0
        && rhs.den.degree().unwrap_or(0) > 0
        && (lhs.den.coefficient(0).is_zero() || rhs.den.coefficient(0).is_zero());
    if r1 == r2 || !has_zero_pole {
        return Ok(false);
    }
    let (r1, r2) = (r1.clone(), r2.clone());
    let (Some(a1), Some(a2)) = (
        alg_quotient(cover, &lhs.arg_num, &lhs.arg_den, b)?,
        alg_quotient(cover, &rhs.arg_num, &rhs.arg_den, b)?,
    ) else {
        return Ok(false);
    };
    let Some((p, q)) = match_power_pair(cover, &a1, &a2, b)? else {
        return Ok(false);
    };
    cover.compare(&a1, &const_alg(Q::zero()), b)?;
    cover.compare(&a1, &const_alg(Q::one()), b)?;
    cover.compare(&a2, &const_alg(Q::zero()), b)?;
    cover.compare(&a2, &const_alg(Q::one()), b)?;
    if !apply_reciprocal_subst(lhs, 1, 1, false, b)?
        || !apply_reciprocal_subst(rhs, p, i64::from(q), false, b)?
    {
        return Ok(false);
    }
    lhs.base = LogBase::Alg(Box::new(copy_alg(&a1, b)?));
    *lhs.arg_num = const_alg(r1);
    *lhs.arg_den = const_alg(Q::one());
    rhs.base = LogBase::Alg(Box::new(a1));
    *rhs.arg_num = const_alg(r2);
    *rhs.arg_den = const_alg(Q::one());
    Ok(true)
}

fn monomial_part(poly: &Poly) -> Option<(usize, Q)> {
    let deg = poly.degree()?;
    if deg == 0 || deg > MAX_COB_POW {
        return None;
    }
    for i in 0..deg {
        if !poly.coefficient(i).is_zero() {
            return None;
        }
    }
    let c = poly.coefficient(deg);
    (!c.is_zero()).then_some((deg, c))
}

pub(super) fn try_change_of_base_div(
    cover: &mut Cover,
    lhs: &LogRat,
    rhs: &LogRat,
    b: &mut Budget,
) -> Result<Option<LogRat>> {
    if !lhs.guards.is_empty()
        || !rhs.guards.is_empty()
        || !lhs.den.is_constant()
        || !rhs.den.is_constant()
        || lhs.den.coefficient(0).is_zero()
        || rhs.den.coefficient(0).is_zero()
    {
        return Ok(None);
    }
    let (Some((k1, c1_raw)), Some((k2, c2_raw))) =
        (monomial_part(&lhs.num), monomial_part(&rhs.num))
    else {
        return Ok(None);
    };
    if k1 != k2 {
        return Ok(None);
    }
    let (Some(u), Some(b_val)) = (
        alg_quotient(cover, &lhs.arg_num, &lhs.arg_den, b)?,
        alg_quotient(cover, &rhs.arg_num, &rhs.arg_den, b)?,
    ) else {
        return Ok(None);
    };
    cover.compare(&b_val, &const_alg(Q::zero()), b)?;
    cover.compare(&b_val, &const_alg(Q::one()), b)?;
    let c1 = c1_raw.div(&lhs.den.coefficient(0), b)?;
    let c2 = c2_raw.div(&rhs.den.coefficient(0), b)?;
    let scale = c1.div(&c2, b)?;
    let Ok(val) = LogRat::read_item(cover, &u, Some(&b_val), b) else {
        return Ok(None);
    };
    if let Item::Log(lg) = &val
        && let super::Log::Rat(lr) = lg.as_ref()
    {
        let mut out = lr.duplicate(b)?.int_power(k1 as i64, b)?;
        out.num = out.num.scale(&scale, b)?;
        out.invalid |= lhs.invalid || rhs.invalid;
        return Ok(Some(out.normalize(b)?));
    }
    if let Some(c) = alg_constant_value(&val, b)?
        && let Some(cp) = rat_pow_checked(&c, k1 as i64, b)?
    {
        let res = scale.mul(&cp, b)?;
        return Ok(Some(lhs.constant_like(res, b)?));
    }
    Ok(None)
}

fn pure_recip_coeff(lr: &LogRat, b: &mut Budget) -> Result<Option<Q>> {
    let guards_ok = lr.guards.is_empty() || (lr.guards.len() == 1 && is_pure_t_poly(&lr.guards[0]));
    if !guards_ok || !lr.num.is_constant() || lr.num.is_zero() || !is_pure_t_poly(&lr.den) {
        return Ok(None);
    }
    Ok(Some(lr.num.coefficient(0).div(&lr.den.coefficient(1), b)?))
}

fn scaled_unit_log(lr: &LogRat, coeff: Q, b: &mut Budget) -> Result<LogRat> {
    Ok(LogRat {
        base: lr.base.duplicate(b)?,
        arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
        arg_den: Box::new(copy_alg(&lr.arg_den, b)?),
        num: Poly::from_coefficients(vec![Q::zero(), coeff]),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: lr.invalid,
    })
}

fn as_recip_log(cover: &mut Cover, lr: &LogRat, b: &mut Budget) -> Result<Option<(LogRat, Q)>> {
    if let Some(c) = pure_recip_coeff(lr, b)? {
        return Ok(Some((scaled_unit_log(lr, Q::one(), b)?, c)));
    }
    let (LogBase::Alg(alg_base), Some((a1, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if !c0.is_zero() || a1.is_zero() {
        return Ok(None);
    }
    let Some(arg) = alg_quotient(cover, &lr.arg_num, &lr.arg_den, b)? else {
        return Ok(None);
    };
    let ConstBaseKind::PrimPower(r, p, q) = classify_const_base(&arg, b)? else {
        return Ok(None);
    };
    if p == 0 {
        return Ok(None);
    }
    cover.compare(alg_base, &const_alg(Q::zero()), b)?;
    cover.compare(alg_base, &const_alg(Q::one()), b)?;
    let coeff = a1.mul(&Q::ratio(p, i64::from(q))?, b)?;
    let unit = LogRat {
        base: LogBase::Prim(r),
        arg_num: Box::new(copy_alg(alg_base, b)?),
        arg_den: Box::new(const_alg(Q::one())),
        num: Poly::from_coefficients(vec![Q::zero(), Q::one()]),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: lr.invalid,
    };
    Ok(Some((unit, coeff)))
}

pub(super) fn try_reciprocal_sum(
    cover: &mut Cover,
    op_name: &str,
    a: &Item,
    d: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if !matches!(op_name, op::ADD | op::SUB) {
        return Ok(None);
    }
    let (Item::Log(la), Item::Log(ld)) = (a, d) else {
        return Ok(None);
    };
    let (super::Log::Rat(ra), super::Log::Rat(rd)) = (la.as_ref(), ld.as_ref()) else {
        return Ok(None);
    };
    let (Some((u1, c1)), Some((u2, c2))) =
        (as_recip_log(cover, ra, b)?, as_recip_log(cover, rd, b)?)
    else {
        return Ok(None);
    };
    if !u1.base.same(&u2.base, cover, b)? {
        return Ok(None);
    }
    let (c1_l2, c2_l1) = (scaled_unit_log(&u2, c1, b)?, scaled_unit_log(&u1, c2, b)?);
    let Some(num_log) = LogRat::combine_two(cover, op_name, &c1_l2, &c2_l1, b)? else {
        return Ok(None);
    };
    let l1_val = Item::Log(Box::new(super::Log::Rat(u1)));
    let l2_val = Item::Log(Box::new(super::Log::Rat(u2)));
    let num_val = Item::Log(Box::new(super::Log::Rat(num_log)));
    let step1 = Item::Factored(Box::new(Factored::combine(op::DIV, &num_val, &l1_val, b)?));
    Ok(Some(Item::Factored(Box::new(Factored::combine(
        op::DIV,
        &step1,
        &l2_val,
        b,
    )?))))
}
