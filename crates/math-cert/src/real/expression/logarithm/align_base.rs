//! Independent checked base alignment for `LogRat` in `math-cert`:
//! power-aligned variable bases, `Prim`-to-`Alg` un-inversion, reciprocal
//! variable-base logs, and logarithm chain-rule products.
use super::super::super::arithmetic::P;
use super::super::exp::alg::{
    alg_binary, alg_constant_value, const_alg, copy_alg, intersect_valid, is_same_value,
};
use super::super::exp::poly::poly_deg;
use super::super::{Meter, Op, Q, Result, SignDomain, Value};
use super::poly::{MAX_LOG_DEG, poly_bits_ok, push_guard, reduced_rat};
use super::rat::{
    ConstBaseKind, LogBase, LogRat, alg_int_pow, base_valid_mask, classify_const_base,
};
use malachite_base::num::arithmetic::traits::Gcd;

pub(super) const POWER_PAIRS: [(i64, u32); 14] = [
    (1, 1),
    (1, 2),
    (2, 1),
    (-1, 1),
    (-2, 1),
    (-1, 2),
    (3, 1),
    (1, 3),
    (-3, 1),
    (-1, 3),
    (4, 1),
    (1, 4),
    (-4, 1),
    (-1, 4),
];

pub(super) fn check_power_pair(
    x: &Value,
    y: &Value,
    p: i64,
    q: u32,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if p == 1 && q == 1 && is_same_value(x, y, line, m)? {
        return Ok(true);
    }
    let p_abs = p.unsigned_abs() as u32;
    let (Ok(yq), Ok(xp)) = (alg_int_pow(y, q, line, m), alg_int_pow(x, p_abs, line, m)) else {
        return Ok(false);
    };
    let ratio = if p > 0 {
        alg_binary(Op::Divide, &yq, &xp, line, m)
    } else {
        alg_binary(Op::Multiply, &yq, &xp, line, m)
    };
    Ok(ratio
        .ok()
        .and_then(|r| alg_constant_value(&r, line, m).ok().flatten())
        .is_some_and(|c| c == Q::one()))
}

/// Checks whether `y^q == x^p` (on positive domains) for a small coprime `(p, q)`.
pub(super) fn match_power_pair(
    x: &Value,
    y: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(i64, u32)>> {
    for (p, q) in POWER_PAIRS {
        if check_power_pair(x, y, p, q, line, m)? {
            return Ok(Some((p, q)));
        }
    }
    Ok(None)
}

pub(super) fn alg_quotient(
    num: &Value,
    den: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if alg_constant_value(den, line, m)?.is_some_and(|c| c == Q::one()) {
        return Ok(Some(copy_alg(num, m)?));
    }
    Ok(alg_binary(Op::Divide, num, den, line, m).ok())
}

/// Computes `(c_d * t)^target_deg * P(c_n / (c_d * t))` in `Q[t]`.
fn subst_reciprocal(
    poly: &[Q],
    c_n: i64,
    c_d: i64,
    target_deg: usize,
    m: &mut Meter<'_>,
) -> Result<Option<P>> {
    if poly.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let deg = poly_deg(poly);
    if deg > target_deg || target_deg > MAX_LOG_DEG || c_n == 0 || c_d <= 0 {
        return Ok(None);
    }
    let bits = m.bits();
    let (qn, qd) = (Q::from_pair(c_n, 1, bits)?, Q::from_pair(c_d, 1, bits)?);
    let mut cn_pows = Vec::with_capacity(deg + 1);
    let mut cur = Q::one();
    for _ in 0..=deg {
        cn_pows.push(cur.clone());
        cur = cur.checked_mul(&qn, bits)?;
    }
    let mut cd_pows = Vec::with_capacity(target_deg + 1);
    cur = Q::one();
    for _ in 0..=target_deg {
        cd_pows.push(cur.clone());
        cur = cur.checked_mul(&qd, bits)?;
    }
    m.pay(target_deg + 1, (target_deg + 1) * size_of::<Q>())?;
    let mut coeffs = vec![Q::zero(); target_deg + 1];
    for (k, a_k) in poly.iter().enumerate() {
        if !a_k.is_zero() {
            coeffs[target_deg - k] = a_k
                .checked_mul(&cn_pows[k], bits)?
                .checked_mul(&cd_pows[target_deg - k], bits)?;
        }
    }
    while coeffs.last().is_some_and(Q::is_zero) {
        coeffs.pop();
    }
    Ok(poly_bits_ok(&coeffs).then_some(coeffs))
}

pub(super) fn apply_reciprocal_subst(
    lr: &mut LogRat,
    c_n: i64,
    c_d: i64,
    need_zero_guard: bool,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let g = i64::try_from(c_n.unsigned_abs().gcd(c_d.unsigned_abs())).unwrap_or(1);
    let (cn, cd) = (c_n / g, c_d / g);
    let target = poly_deg(&lr.num).max(poly_deg(&lr.den));
    let Some(num) = subst_reciprocal(&lr.num, cn, cd, target, m)? else {
        return Ok(false);
    };
    let Some(den) = subst_reciprocal(&lr.den, cn, cd, target, m)? else {
        return Ok(false);
    };
    let mut guards = Vec::new();
    for gd in &lr.guards {
        let dg = poly_deg(gd);
        let Some(sg) = subst_reciprocal(gd, cn, cd, dg, m)? else {
            return Ok(false);
        };
        if !push_guard(&mut guards, &sg, m)? {
            return Ok(false);
        }
    }
    let t_poly = vec![Q::zero(), Q::one()];
    if need_zero_guard && !push_guard(&mut guards, &t_poly, m)? {
        return Ok(false);
    }
    let Some(lead) = den.last().cloned().filter(|c| !c.is_zero()) else {
        return Ok(false);
    };
    let inv = Q::one().checked_div(&lead, m.bits())?;
    let num_s = crate::poly_q::poly_scale(&inv, &num, m.bits())?;
    let den_s = crate::poly_q::poly_scale(&inv, &den, m.bits())?;
    if !poly_bits_ok(&num_s) || !poly_bits_ok(&den_s) {
        return Ok(false);
    }
    lr.num = num_s;
    lr.den = den_s;
    lr.guards = guards;
    Ok(true)
}

fn try_uninvert_prim(
    alg_base: &Value,
    prim_lr: &mut LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let LogBase::Prim(r) = &prim_lr.base else {
        return Ok(false);
    };
    let r = r.clone();
    let Some(arg) = alg_quotient(&prim_lr.arg_num, &prim_lr.arg_den, line, m)? else {
        return Ok(false);
    };
    let Some((p, q)) = match_power_pair(alg_base, &arg, line, m)? else {
        return Ok(false);
    };
    let base_ok = base_valid_mask(alg_base, line, m)?;
    prim_lr.valid = intersect_valid(&prim_lr.valid, &base_ok, m)?;
    if !apply_reciprocal_subst(prim_lr, p, i64::from(q), false, m)? {
        return Ok(false);
    }
    prim_lr.base = LogBase::Alg(Box::new(copy_alg(alg_base, m)?));
    *prim_lr.arg_num = const_alg(r, line);
    *prim_lr.arg_den = const_alg(Q::one(), line);
    Ok(true)
}

pub(super) fn try_align_bases(
    lhs: &mut LogRat,
    rhs: &mut LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    if let (LogBase::Alg(b1), LogBase::Prim(_)) = (&lhs.base, &rhs.base) {
        let b1_copy = copy_alg(b1, m)?;
        if try_uninvert_prim(&b1_copy, rhs, line, m)? {
            return Ok(true);
        }
    }
    if let (LogBase::Prim(_), LogBase::Alg(b2)) = (&lhs.base, &rhs.base) {
        let b2_copy = copy_alg(b2, m)?;
        if try_uninvert_prim(&b2_copy, lhs, line, m)? {
            return Ok(true);
        }
    }
    if super::laws::try_align_surd_or_recip(lhs, rhs, line, m)? {
        return Ok(true);
    }
    let (LogBase::Alg(b1), LogBase::Alg(b2)) = (&lhs.base, &rhs.base) else {
        return Ok(false);
    };
    if let Some((p, q)) = match_power_pair(b1, b2, line, m)? {
        if rhs.apply_affine_subst(i64::from(q) * p.signum(), 0, p.unsigned_abs() as u32, m)? {
            rhs.base = lhs.base.duplicate(m)?;
            return Ok(true);
        }
        return Ok(false);
    }
    let (Some(a1), Some(a2)) = (
        alg_quotient(&lhs.arg_num, &lhs.arg_den, line, m)?,
        alg_quotient(&rhs.arg_num, &rhs.arg_den, line, m)?,
    ) else {
        return Ok(false);
    };
    let (Some((p, q)), Some((r, s))) = (
        match_power_pair(b1, &a2, line, m)?,
        match_power_pair(b2, &a1, line, m)?,
    ) else {
        return Ok(false);
    };
    let (Some(cn), Some(cd)) = (p.checked_mul(r), i64::from(q).checked_mul(i64::from(s))) else {
        return Ok(false);
    };
    if !apply_reciprocal_subst(rhs, cn, cd, true, m)? {
        return Ok(false);
    }
    rhs.base = lhs.base.duplicate(m)?;
    *rhs.arg_num = copy_alg(&lhs.arg_num, m)?;
    *rhs.arg_den = copy_alg(&lhs.arg_den, m)?;
    Ok(true)
}

fn try_chain_const(
    x: &LogRat,
    v: &Value,
    scale: &Q,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRat>> {
    let bits = m.bits();
    match &x.base {
        LogBase::Prim(r) => match classify_const_base(v, m)? {
            ConstBaseKind::One => Ok(Some(x.constant_like(Q::zero(), valid.to_vec(), m)?)),
            ConstBaseKind::PrimPower(rv, pv, qv) if rv == *r => {
                let c = scale.checked_mul(&reduced_rat(pv, i64::from(qv), bits)?, bits)?;
                Ok(Some(x.constant_like(c, valid.to_vec(), m)?))
            }
            _ => Ok(None),
        },
        LogBase::Alg(bx) => {
            if matches!(classify_const_base(v, m)?, ConstBaseKind::One) {
                return Ok(Some(x.constant_like(Q::zero(), valid.to_vec(), m)?));
            }
            if let Some((p2, q2)) = match_power_pair(bx, v, line, m)? {
                let c = scale.checked_mul(&reduced_rat(p2, i64::from(q2), bits)?, bits)?;
                return Ok(Some(x.constant_like(c, valid.to_vec(), m)?));
            }
            Ok(None)
        }
        LogBase::Natural | LogBase::Surd(_) => Ok(None),
    }
}

fn chain_product_dir(
    x: &LogRat,
    y: &LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRat>> {
    let (Some((k1, c1)), Some((k2, c2))) = (x.linear_parts(), y.linear_parts()) else {
        return Ok(None);
    };
    if !c1.is_zero() || !c2.is_zero() || k1.is_zero() || k2.is_zero() {
        return Ok(None);
    }
    if !x.guards.is_empty() || !y.guards.is_empty() {
        return Ok(None);
    }
    let LogBase::Alg(b2) = &y.base else {
        return Ok(None);
    };
    let Some(u) = alg_quotient(&x.arg_num, &x.arg_den, line, m)? else {
        return Ok(None);
    };
    let Some((p, q)) = match_power_pair(&u, b2, line, m)? else {
        return Ok(None);
    };
    let bits = m.bits();
    let factor = reduced_rat(i64::from(q), p, bits)?;
    let scale = k1.checked_mul(&k2, bits)?.checked_mul(&factor, bits)?;
    let valid = intersect_valid(&x.valid, &y.valid, m)?;
    if let Some(v) = alg_quotient(&y.arg_num, &y.arg_den, line, m)?
        && let Some(c) = try_chain_const(x, &v, &scale, &valid, line, m)?
    {
        return Ok(Some(c));
    }
    Ok(Some(
        LogRat {
            base: x.base.duplicate(m)?,
            arg_num: Box::new(copy_alg(&y.arg_num, m)?),
            arg_den: Box::new(copy_alg(&y.arg_den, m)?),
            num: vec![Q::zero(), scale],
            den: vec![Q::one()],
            guards: Vec::new(),
            valid,
        }
        .normalize(m)?,
    ))
}

pub(super) enum BaseAlign {
    Aligned,
    Chained(Box<LogRat>),
    Incompatible,
}

pub(super) fn align_or_chain(
    op: Op,
    a: &LogRat,
    d: &LogRat,
    lhs: &mut LogRat,
    rhs: &mut LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<BaseAlign> {
    if lhs.base.same(&rhs.base, line, m)? {
        return Ok(BaseAlign::Aligned);
    }
    if op == Op::Multiply
        && let Some(res) = try_chain_product(a, d, line, m)?
    {
        return Ok(BaseAlign::Chained(Box::new(res)));
    }
    if try_align_bases(lhs, rhs, line, m)? {
        Ok(BaseAlign::Aligned)
    } else {
        Ok(BaseAlign::Incompatible)
    }
}

pub(super) fn try_chain_product(
    a: &LogRat,
    d: &LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<LogRat>> {
    if let Some(res) = chain_product_dir(a, d, line, m)? {
        return Ok(Some(res));
    }
    chain_product_dir(d, a, line, m)
}

impl LogRat {
    pub(in crate::real::expression) fn align_to_coord(
        &self,
        base: &LogBase,
        arg_num: &Value,
        arg_den: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let mut moved = self.duplicate(m)?;
        if !moved.base.same(base, line, m)? {
            let mut target = Self {
                base: base.duplicate(m)?,
                arg_num: Box::new(copy_alg(arg_num, m)?),
                arg_den: Box::new(copy_alg(arg_den, m)?),
                num: vec![Q::zero(), Q::one()],
                den: vec![Q::one()],
                guards: Vec::new(),
                valid: vec![true; line.len()],
            };
            if !try_align_bases(&mut target, &mut moved, line, m)?
                || !moved.base.same(base, line, m)?
            {
                return Ok(None);
            }
        }
        let Some((p, k, q)) = Self::align_raw_args(
            base,
            (&moved.arg_num, &moved.arg_den),
            (arg_num, arg_den),
            line,
            m,
        )?
        else {
            return Ok(None);
        };
        if !moved.apply_affine_subst(p, k, q, m)? {
            return Ok(None);
        }
        *moved.arg_num = copy_alg(arg_num, m)?;
        *moved.arg_den = copy_alg(arg_den, m)?;
        Ok(Some(moved))
    }
}
