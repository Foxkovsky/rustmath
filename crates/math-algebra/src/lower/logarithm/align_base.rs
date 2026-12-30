//! Power-aligned variable bases, `Prim`-to-`Alg` un-inversion, reciprocal
//! variable-base logs, and logarithm chain-rule products in `math-algebra`.
use super::super::exp::alg::{alg_binary, alg_constant_value, const_alg, copy_alg};
use super::super::{Budget, Cover, Form, Item, Poly, Q, Result};
use super::poly::{MAX_LOG_DEG, poly_bits_ok, push_guard};
use super::rat::{ConstBaseKind, LogBase, LogRat, alg_int_pow, classify_const_base};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

// In a reduced rational function, taking a nonzero power multiplies
// max(deg numerator, deg denominator) by the absolute exponent.
// This works even for equal degrees, poles and negative exponents.
fn height(f: &crate::Fraction) -> u32 {
    f.numerator()
        .degree()
        .unwrap_or(0)
        .max(f.denominator().degree().unwrap_or(0)) as u32
}

pub(super) fn arg_height((n, d): (&Item, &Item), b: &mut Budget) -> Result<Option<u32>> {
    let (Item::Value(Form::PLAIN, n), Item::Value(Form::PLAIN, d)) = (n, d) else {
        return Ok(None);
    };
    if d.numerator().is_constant() && d.denominator().is_constant() {
        return Ok(Some(height(n)));
    }
    Ok(Some(height(&n.combine(crate::Binary::Divide, d, b)?)))
}

// Rank a pair of rational functions without searching a grid. For constants
// or other types, fall back to bounded coprime candidates.
pub(super) fn candidates(
    degrees: Option<(u32, u32)>,
    cap: u32,
) -> impl Iterator<Item = (i64, u32)> {
    let ratio = degrees.filter(|&(a, b)| a != 0 || b != 0).map(|(a, b)| {
        let g = a.gcd(b);
        (b / g, a / g)
    });
    let bound = if ratio.is_some() { 0 } else { cap };
    let small = (1..=bound).flat_map(move |q| {
        (1..=bound)
            .filter(move |&p| p.gcd(q) == 1)
            .map(move |p| (p, q))
    });
    ratio
        .into_iter()
        .filter(|&(p, q)| (1..=16).contains(&p) && (1..=16).contains(&q))
        .chain(small)
        .flat_map(|(p, q)| [(i64::from(p), q), (-i64::from(p), q)])
}

pub(super) fn power_pairs(x: &Item, y: &Item) -> impl Iterator<Item = (i64, u32)> {
    let degrees = match (x, y) {
        (Item::Value(Form::PLAIN, x), Item::Value(Form::PLAIN, y)) => Some((height(x), height(y))),
        _ => None,
    };
    candidates(degrees, 4)
}

/// Checks whether `y^q == x^p` (on positive domains) for a small coprime `(p, q)`.
pub(in crate::lower) fn match_power_pair(
    cover: &mut Cover,
    x: &Item,
    y: &Item,
    b: &mut Budget,
) -> Result<Option<(i64, u32)>> {
    let one = const_alg(Q::one());
    for (p, q) in power_pairs(x, y) {
        if let Some(hit) =
            super::combine::check_align_ratio(cover, (y, &one), (x, &one), p, q, None, b)?
        {
            cover.power_relation(hit, b)?;
            return Ok(Some((hit.0, hit.2)));
        }
    }
    Ok(None)
}

pub(super) fn alg_quotient(
    cover: &mut Cover,
    num: &Item,
    den: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if alg_constant_value(den, b)?.is_some_and(|c| c.is_one()) {
        return Ok(Some(copy_alg(num, b)?));
    }
    Ok(alg_binary(cover, op::DIV, num, den, b).ok())
}

/// Computes `(c_d * t)^target_deg * P(c_n / (c_d * t))` in `Q[t]`.
fn subst_reciprocal(
    poly: &Poly,
    c_n: i64,
    c_d: i64,
    target_deg: usize,
    b: &mut Budget,
) -> Result<Option<Poly>> {
    if poly.is_zero() {
        return Ok(Some(Poly::zero()));
    }
    let deg = poly.degree().unwrap_or(0);
    if deg > target_deg || target_deg > MAX_LOG_DEG || c_n == 0 || c_d <= 0 {
        return Ok(None);
    }
    let (qn, qd) = (Q::from(c_n), Q::from(c_d));
    let mut cn_pows = Vec::with_capacity(deg + 1);
    let mut cur = Q::one();
    for _ in 0..=deg {
        cn_pows.push(cur.clone());
        cur = cur.mul(&qn, b)?;
    }
    let mut cd_pows = Vec::with_capacity(target_deg + 1);
    cur = Q::one();
    for _ in 0..=target_deg {
        cd_pows.push(cur.clone());
        cur = cur.mul(&qd, b)?;
    }
    let mut coeffs = vec![Q::zero(); target_deg + 1];
    for (k, a_k) in poly.coefficients().iter().enumerate() {
        if !a_k.is_zero() {
            coeffs[target_deg - k] = a_k.mul(&cn_pows[k], b)?.mul(&cd_pows[target_deg - k], b)?;
        }
    }
    let out = Poly::from_coefficients(coeffs);
    Ok(poly_bits_ok(&out).then_some(out))
}

pub(super) fn apply_reciprocal_subst(
    lr: &mut LogRat,
    c_n: i64,
    c_d: i64,
    need_zero_guard: bool,
    b: &mut Budget,
) -> Result<bool> {
    let g = c_n.unsigned_abs().gcd(c_d.unsigned_abs()) as i64;
    let (cn, cd) = (c_n / g, c_d / g);
    let target = lr
        .num
        .degree()
        .unwrap_or(0)
        .max(lr.den.degree().unwrap_or(0));
    let Some(num) = subst_reciprocal(&lr.num, cn, cd, target, b)? else {
        return Ok(false);
    };
    let Some(den) = subst_reciprocal(&lr.den, cn, cd, target, b)? else {
        return Ok(false);
    };
    let mut guards = Vec::new();
    for gd in &lr.guards {
        let dg = gd.degree().unwrap_or(0);
        let Some(sg) = subst_reciprocal(gd, cn, cd, dg, b)? else {
            return Ok(false);
        };
        if !push_guard(&mut guards, &sg, b)? {
            return Ok(false);
        }
    }
    if need_zero_guard && !push_guard(&mut guards, &Poly::variable(), b)? {
        return Ok(false);
    }
    let Some(lead) = den.leading().cloned().filter(|c| !c.is_zero()) else {
        return Ok(false);
    };
    let inv = Q::one().div(&lead, b)?;
    lr.num = num.scale(&inv, b)?;
    lr.den = den.scale(&inv, b)?;
    lr.guards = guards;
    Ok(poly_bits_ok(&lr.num) && poly_bits_ok(&lr.den))
}

fn try_uninvert_prim(
    cover: &mut Cover,
    alg_base: &Item,
    prim_lr: &mut LogRat,
    b: &mut Budget,
) -> Result<bool> {
    let LogBase::Prim(r) = &prim_lr.base else {
        return Ok(false);
    };
    let r = r.clone();
    let Some(arg) = alg_quotient(cover, &prim_lr.arg_num, &prim_lr.arg_den, b)? else {
        return Ok(false);
    };
    let Some((p, q)) = match_power_pair(cover, alg_base, &arg, b)? else {
        return Ok(false);
    };
    cover.compare(alg_base, &const_alg(Q::zero()), b)?;
    cover.compare(alg_base, &const_alg(Q::one()), b)?;
    if !apply_reciprocal_subst(prim_lr, p, i64::from(q), false, b)? {
        return Ok(false);
    }
    prim_lr.base = LogBase::Alg(Box::new(copy_alg(alg_base, b)?));
    *prim_lr.arg_num = const_alg(r);
    *prim_lr.arg_den = const_alg(Q::one());
    Ok(true)
}

/// Aligns different bases of `lhs` and `rhs`:
/// 1. `Prim(r)` un-inversion against `Alg(b1)`
/// 2. Power-aligned variable bases (`b2^q == b1^p`)
/// 3. Reciprocal variable-base logs (`arg2^q == b1^p` and `arg1^s == b2^r`)
pub(super) fn try_align_bases(
    cover: &mut Cover,
    lhs: &mut LogRat,
    rhs: &mut LogRat,
    b: &mut Budget,
) -> Result<bool> {
    if let (LogBase::Alg(b1), LogBase::Prim(_)) = (&lhs.base, &rhs.base) {
        let b1_copy = copy_alg(b1, b)?;
        if try_uninvert_prim(cover, &b1_copy, rhs, b)? {
            return Ok(true);
        }
    }
    if let (LogBase::Prim(_), LogBase::Alg(b2)) = (&lhs.base, &rhs.base) {
        let b2_copy = copy_alg(b2, b)?;
        if try_uninvert_prim(cover, &b2_copy, lhs, b)? {
            return Ok(true);
        }
    }
    if super::laws::try_align_surd_or_recip(cover, lhs, rhs, b)? {
        return Ok(true);
    }
    let (LogBase::Alg(b1), LogBase::Alg(b2)) = (&lhs.base, &rhs.base) else {
        return Ok(false);
    };
    if let Some((p, q)) = match_power_pair(cover, b1, b2, b)? {
        if rhs.apply_affine_subst(i64::from(q) * p.signum(), 0, p.unsigned_abs() as u32, b)? {
            rhs.base = lhs.base.duplicate(b)?;
            return Ok(true);
        }
        return Ok(false);
    }
    let one = const_alg(Q::one());
    let (Some((p, k, q)), Some((r, j, s))) = (
        LogRat::align_raw_args(
            cover,
            &lhs.base,
            (&lhs.arg_num, &lhs.arg_den),
            (b2, &one),
            b,
        )?,
        LogRat::align_raw_args(
            cover,
            &rhs.base,
            (&rhs.arg_num, &rhs.arg_den),
            (b1, &one),
            b,
        )?,
    ) else {
        return Ok(false);
    };
    let argument = copy_alg(b2, b)?;
    if !lhs.apply_affine_subst(p, k, q, b)?
        || !rhs.apply_affine_subst(r, j, s, b)?
        || !apply_reciprocal_subst(rhs, 1, 1, true, b)?
    {
        return Ok(false);
    }
    *lhs.arg_num = argument;
    *lhs.arg_den = one;
    rhs.base = lhs.base.duplicate(b)?;
    *rhs.arg_num = copy_alg(&lhs.arg_num, b)?;
    *rhs.arg_den = const_alg(Q::one());
    Ok(true)
}

fn try_chain_const(
    cover: &mut Cover,
    x: &LogRat,
    v: &Item,
    scale: &Q,
    b: &mut Budget,
) -> Result<Option<LogRat>> {
    match &x.base {
        LogBase::Prim(r) => match classify_const_base(v, b)? {
            ConstBaseKind::One => Ok(Some(x.constant_like(Q::zero(), b)?)),
            ConstBaseKind::PrimPower(rv, pv, qv) if rv == *r => {
                let c = scale.mul(&Q::ratio(pv, i64::from(qv))?, b)?;
                Ok(Some(x.constant_like(c, b)?))
            }
            _ => Ok(None),
        },
        LogBase::Alg(bx) => {
            if matches!(classify_const_base(v, b)?, ConstBaseKind::One) {
                return Ok(Some(x.constant_like(Q::zero(), b)?));
            }
            if let Some((p2, q2)) = match_power_pair(cover, bx, v, b)? {
                let c = scale.mul(&Q::ratio(p2, i64::from(q2))?, b)?;
                return Ok(Some(x.constant_like(c, b)?));
            }
            Ok(None)
        }
        LogBase::Natural | LogBase::Surd(_) => Ok(None),
    }
}

fn chain_product_dir(
    cover: &mut Cover,
    x: &LogRat,
    y: &LogRat,
    b: &mut Budget,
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
    let Some(u) = alg_quotient(cover, &x.arg_num, &x.arg_den, b)? else {
        return Ok(None);
    };
    let Some((p, q)) = match_power_pair(cover, &u, b2, b)? else {
        return Ok(None);
    };
    let scale = k1.mul(&k2, b)?.mul(&Q::ratio(i64::from(q), p)?, b)?;
    x.domain_cuts(cover, b)?;
    y.domain_cuts(cover, b)?;
    if let Some(v) = alg_quotient(cover, &y.arg_num, &y.arg_den, b)?
        && let Some(c) = try_chain_const(cover, x, &v, &scale, b)?
    {
        return Ok(Some(c));
    }
    Ok(Some(
        LogRat {
            base: x.base.duplicate(b)?,
            arg_num: Box::new(copy_alg(&y.arg_num, b)?),
            arg_den: Box::new(copy_alg(&y.arg_den, b)?),
            num: Poly::from_coefficients(vec![Q::zero(), scale]),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: x.invalid || y.invalid,
        }
        .normalize(b)?,
    ))
}

/// Aligns different bases of `lhs` and `rhs`, or collapses a chain-rule product.
pub(super) enum BaseAlign {
    Aligned,
    Chained(LogRat),
    Incompatible,
}

pub(super) fn align_or_chain(
    cover: &mut Cover,
    op_name: &str,
    a: &LogRat,
    d: &LogRat,
    lhs: &mut LogRat,
    rhs: &mut LogRat,
    b: &mut Budget,
) -> Result<BaseAlign> {
    if lhs.base.same(&rhs.base, cover, b)? {
        return Ok(BaseAlign::Aligned);
    }
    if op_name == op::MUL
        && let Some(res) = try_chain_product(cover, a, d, b)?
    {
        return Ok(BaseAlign::Chained(res));
    }
    if try_align_bases(cover, lhs, rhs, b)? {
        Ok(BaseAlign::Aligned)
    } else {
        Ok(BaseAlign::Incompatible)
    }
}

/// Logarithm chain-rule product: `(a * log_{b1}(u)) * (d * log_{b2}(v))` where `b2^q == u^p`.
pub(super) fn try_chain_product(
    cover: &mut Cover,
    a: &LogRat,
    d: &LogRat,
    b: &mut Budget,
) -> Result<Option<LogRat>> {
    if let Some(res) = chain_product_dir(cover, a, d, b)? {
        return Ok(Some(res));
    }
    chain_product_dir(cover, d, a, b)
}

impl LogRat {
    pub(in crate::lower) fn emit_root_cut_on(
        cover: &mut Cover,
        base: &LogBase,
        arg_num: &Item,
        arg_den: &Item,
        p: i64,
        q: u32,
        b: &mut Budget,
    ) -> Result<()> {
        use super::super::exp::alg::alg_scale;
        use super::super::exp::poly::rat_pow_checked;
        use super::poly::MAX_LOG_MERGE_EXP;
        let lhs = alg_int_pow(cover, arg_num, q, b)?;
        let den_q = alg_int_pow(cover, arg_den, q, b)?;
        if p == 0 {
            return cover.compare(&lhs, &den_q, b);
        }
        match base {
            LogBase::Natural => Err(super::super::Error::Unsupported(
                "transcendental natural log level",
            )),
            LogBase::Prim(r) => {
                let Some(c) = rat_pow_checked(r, p, b)? else {
                    return Err(super::super::Error::Unsupported(
                        "logarithmic level bit budget",
                    ));
                };
                let rhs = alg_scale(cover, &den_q, &c, b)?;
                cover.compare(&lhs, &rhs, b)
            }
            LogBase::Surd(qb) => super::laws::emit_surd_level_cut(cover, qb, &lhs, &den_q, p, q, b),
            LogBase::Alg(base_item) => {
                if p.unsigned_abs() > MAX_LOG_MERGE_EXP as u64 {
                    return Err(super::super::Error::Unsupported(
                        "variable-base log level limit",
                    ));
                }
                let bp = alg_int_pow(cover, base_item, p.unsigned_abs() as u32, b)?;
                if p > 0 {
                    let rhs = alg_binary(cover, op::MUL, &den_q, &bp, b)?;
                    cover.compare(&lhs, &rhs, b)
                } else {
                    let l_scaled = alg_binary(cover, op::MUL, &lhs, &bp, b)?;
                    cover.compare(&l_scaled, &den_q, b)
                }
            }
        }
    }

    pub(in crate::lower) fn align_to_coord(
        &self,
        cover: &mut Cover,
        base: &LogBase,
        arg_num: &Item,
        arg_den: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let mut moved = self.duplicate(b)?;
        if !moved.base.same(base, cover, b)? {
            let mut target = Self {
                base: base.duplicate(b)?,
                arg_num: Box::new(copy_alg(arg_num, b)?),
                arg_den: Box::new(copy_alg(arg_den, b)?),
                num: Poly::variable(),
                den: Poly::one(),
                guards: Vec::new(),
                invalid: false,
            };
            if !try_align_bases(cover, &mut target, &mut moved, b)?
                || !moved.base.same(base, cover, b)?
            {
                return Ok(None);
            }
        }
        let Some((p, k, q)) = Self::align_raw_args(
            cover,
            base,
            (&moved.arg_num, &moved.arg_den),
            (arg_num, arg_den),
            b,
        )?
        else {
            return Ok(None);
        };
        if !moved.apply_affine_subst(p, k, q, b)? {
            return Ok(None);
        }
        *moved.arg_num = copy_alg(arg_num, b)?;
        *moved.arg_den = copy_alg(arg_den, b)?;
        Ok(Some(moved))
    }
}
