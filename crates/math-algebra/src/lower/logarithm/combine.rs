//! Affine argument alignment, linear sum merging, and rational binary
//! combination for `LogRat` in `math-algebra`.
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, is_algebraic,
    plain_const_value,
};
use super::super::exp::poly::exact_log_int;
use super::super::{Budget, Cover, Error, Form, Item, Poly, Q, Result};
use super::poly::{MAX_LOG_ALIGN_EXP, MAX_LOG_MERGE_EXP, push_guard};
use super::rat::{ConstBaseKind, LogBase, LogRat, alg_int_pow, classify_const_base};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

fn plain_deg_diff(n: &Item, d: &Item) -> Option<i64> {
    let (Item::Value(Form::PLAIN, fn_), Item::Value(Form::PLAIN, fd)) = (n, d) else {
        return None;
    };
    let dn = fn_.numerator().degree()? as i64 - fn_.denominator().degree()? as i64;
    let dd = fd.numerator().degree()? as i64 - fd.denominator().degree()? as i64;
    Some(dn - dd)
}

fn check_align_ratio(
    cover: &mut Cover,
    lhs: &LogRat,
    rhs: &LogRat,
    p: i64,
    q: u32,
    prim: Option<&Q>,
    b: &mut Budget,
) -> Result<Option<(i64, i64, u32)>> {
    let p_abs = p.unsigned_abs() as u32;
    let (Ok(n1q), Ok(d1q), Ok(n2p), Ok(d2p)) = (
        alg_int_pow(cover, &lhs.arg_num, q, b),
        alg_int_pow(cover, &lhs.arg_den, q, b),
        alg_int_pow(cover, &rhs.arg_num, p_abs, b),
        alg_int_pow(cover, &rhs.arg_den, p_abs, b),
    ) else {
        return Ok(None);
    };
    let (Ok(num_side), Ok(den_side)) = (
        alg_binary(cover, op::MUL, &n1q, if p > 0 { &d2p } else { &n2p }, b),
        alg_binary(cover, op::MUL, &d1q, if p > 0 { &n2p } else { &d2p }, b),
    ) else {
        return Ok(None);
    };
    let Ok(ratio) = alg_binary(cover, op::DIV, &num_side, &den_side, b) else {
        return Ok(None);
    };
    let Some(gamma) = alg_constant_value(&ratio, b)? else {
        return Ok(None);
    };
    if !gamma.sign().is_gt() {
        return Ok(None);
    }
    if gamma.is_one() {
        return Ok(Some((p, 0, q)));
    }
    if let Some(r) = prim
        && let Some(k) = exact_log_int(&gamma, r, b)?
        && k.unsigned_abs() <= MAX_LOG_MERGE_EXP as u64
    {
        return Ok(Some((p, k, q)));
    }
    Ok(None)
}

fn linear_merge_exponents(a1: &Q, a2: &Q) -> Option<(i64, i64, i64, u64)> {
    let (Some((n1, d1)), Some((n2, d2))) = (a1.exponent(), a2.exponent()) else {
        return None;
    };
    let lcm_d = (u64::from(d1) / u64::from(d1.gcd(d2))).checked_mul(u64::from(d2))?;
    if lcm_d > MAX_LOG_MERGE_EXP as u64 {
        return None;
    }
    let m1 = n1.checked_mul((lcm_d / u64::from(d1)) as i64)?;
    let m2 = n2.checked_mul((lcm_d / u64::from(d2)) as i64)?;
    let g_i64 = i64::try_from(m1.unsigned_abs().gcd(m2.unsigned_abs())).unwrap_or(1);
    let (e1, e2) = (m1 / g_i64, m2 / g_i64);
    (e1.unsigned_abs() <= MAX_LOG_MERGE_EXP as u64 && e2.unsigned_abs() <= MAX_LOG_MERGE_EXP as u64)
        .then_some((e1, e2, g_i64, lcm_d))
}

impl LogRat {
    fn align_args(
        cover: &mut Cover,
        lhs: &Self,
        rhs: &Self,
        b: &mut Budget,
    ) -> Result<Option<(i64, i64, u32)>> {
        let deg1 = plain_deg_diff(&lhs.arg_num, &lhs.arg_den);
        let deg2 = plain_deg_diff(&rhs.arg_num, &rhs.arg_den);
        let has_quad = [&lhs.arg_num, &lhs.arg_den, &rhs.arg_num, &rhs.arg_den]
            .into_iter()
            .any(|x| matches!(x.as_ref(), Item::Quadratic(_)));
        let max_exp = if deg1.is_some() && deg2.is_some() {
            MAX_LOG_ALIGN_EXP
        } else if has_quad {
            1
        } else {
            2
        };
        let prim = match &lhs.base {
            LogBase::Prim(r) => Some(r),
            _ => None,
        };
        for q in 1..=max_exp {
            for p_abs in 1..=max_exp {
                if p_abs.gcd(q) != 1 {
                    continue;
                }
                for sign in [1i64, -1i64] {
                    let p = sign * i64::from(p_abs);
                    if let (Some(d1), Some(d2)) = (deg1, deg2)
                        && i64::from(q) * d1 != p * d2
                    {
                        continue;
                    }
                    b.work(1)?;
                    if let Some(hit) = check_align_ratio(cover, lhs, rhs, p, q, prim, b)? {
                        return Ok(Some(hit));
                    }
                }
            }
        }
        Ok(None)
    }

    fn merge_linear(
        cover: &mut Cover,
        op_name: &str,
        lhs: &Self,
        rhs: &Self,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let (Some((a1, c1)), Some((mut a2, mut c2))) = (lhs.linear_parts(), rhs.linear_parts())
        else {
            return Ok(None);
        };
        if op_name == op::SUB {
            a2 = a2.neg();
            c2 = c2.neg();
        }
        let c_sum = c1.add(&c2, b)?;
        if a1.is_zero() {
            let mut out = rhs.duplicate(b)?;
            out.num = Poly::from_coefficients(vec![c_sum, a2]);
            out.invalid |= lhs.invalid;
            return Ok(Some(out.normalize(b)?));
        }
        if a2.is_zero() {
            let mut out = lhs.duplicate(b)?;
            out.num = Poly::from_coefficients(vec![c_sum, a1]);
            out.invalid |= rhs.invalid;
            return Ok(Some(out.normalize(b)?));
        }
        let Some((e1, e2, g_i64, lcm_d)) = linear_merge_exponents(&a1, &a2) else {
            return Ok(None);
        };
        let raise_pair =
            |cover: &mut Cover, r: &Self, e: i64, b: &mut Budget| -> Result<(Item, Item)> {
                let eu = e.unsigned_abs() as u32;
                let n = alg_int_pow(cover, &r.arg_num, eu, b)?;
                let d = alg_int_pow(cover, &r.arg_den, eu, b)?;
                Ok(if e > 0 { (n, d) } else { (d, n) })
            };
        let (l_num, l_den) = raise_pair(cover, lhs, e1, b)?;
        let (r_num, r_den) = raise_pair(cover, rhs, e2, b)?;
        let arg_num = alg_binary(cover, op::MUL, &l_num, &r_num, b)?;
        let arg_den = alg_binary(cover, op::MUL, &l_den, &r_den, b)?;
        let scale = Q::ratio(g_i64, lcm_d as i64)?;
        Ok(Some(
            Self {
                base: lhs.base.duplicate(b)?,
                arg_num: Box::new(arg_num),
                arg_den: Box::new(arg_den),
                num: Poly::from_coefficients(vec![c_sum, scale]),
                den: Poly::one(),
                guards: Vec::new(),
                invalid: lhs.invalid || rhs.invalid,
            }
            .normalize(b)?,
        ))
    }

    fn combine_aligned_polys(
        op_name: &str,
        lhs: (&Poly, &Poly),
        rhs: (&Poly, &Poly),
        guards: &mut Vec<Poly>,
        invalid: &mut bool,
        b: &mut Budget,
    ) -> Result<Option<(Poly, Poly)>> {
        let ((ln, ld), (rn, rd)) = (lhs, rhs);
        Ok(Some(match op_name {
            op::ADD | op::SUB => {
                let left = ln.mul(rd, b)?;
                let right = rn.mul(ld, b)?;
                let num = if op_name == op::SUB {
                    left.sub(&right, b)?
                } else {
                    left.add(&right, b)?
                };
                (num, ld.mul(rd, b)?)
            }
            op::MUL => (ln.mul(rn, b)?, ld.mul(rd, b)?),
            op::DIV => {
                if rn.is_zero() {
                    *invalid = true;
                    (Poly::zero(), Poly::one())
                } else {
                    if !push_guard(guards, rn, b)? || !push_guard(guards, rd, b)? {
                        return Ok(None);
                    }
                    (ln.mul(rd, b)?, ld.mul(rn, b)?)
                }
            }
            _ => return Ok(None),
        }))
    }

    pub(super) fn combine_two(
        cover: &mut Cover,
        op_name: &str,
        a: &Self,
        d: &Self,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        if a.invalid || d.invalid {
            a.domain_cuts(cover, b)?;
            d.domain_cuts(cover, b)?;
            return Ok(Some(Self::invalid_atom()));
        }
        if !a.base.same(&d.base, cover, b)? {
            return Ok(None);
        }
        let mut lhs = a.duplicate(b)?;
        let mut rhs = d.duplicate(b)?;
        let (base_out, arg_num_out, arg_den_out) =
            if let Some((p, k, q)) = Self::align_args(cover, &lhs, &rhs, b)? {
                if p.unsigned_abs() == 1 && q > 1 {
                    if !rhs.apply_affine_subst(p * i64::from(q), -p * k, 1, b)? {
                        return Ok(None);
                    }
                    (lhs.base, lhs.arg_num, lhs.arg_den)
                } else {
                    if !lhs.apply_affine_subst(p, k, q, b)? {
                        return Ok(None);
                    }
                    (rhs.base, rhs.arg_num, rhs.arg_den)
                }
            } else if matches!(op_name, op::ADD | op::SUB) {
                return Self::merge_linear(cover, op_name, &lhs, &rhs, b);
            } else {
                return Ok(None);
            };
        let mut guards = std::mem::take(&mut lhs.guards);
        for g in std::mem::take(&mut rhs.guards) {
            if !push_guard(&mut guards, &g, b)? {
                return Ok(None);
            }
        }
        let mut invalid = lhs.invalid || rhs.invalid;
        let Some((num, den)) = Self::combine_aligned_polys(
            op_name,
            (&lhs.num, &lhs.den),
            (&rhs.num, &rhs.den),
            &mut guards,
            &mut invalid,
            b,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(
            Self {
                base: base_out,
                arg_num: arg_num_out,
                arg_den: arg_den_out,
                num,
                den,
                guards,
                invalid,
            }
            .normalize(b)?,
        ))
    }

    pub(super) fn combine_item(
        cover: &mut Cover,
        op_name: &str,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        match (a, d) {
            (Item::Log(la), Item::Log(ld)) => match (la.as_ref(), ld.as_ref()) {
                (super::Log::Rat(ra), super::Log::Rat(rd)) => {
                    Self::combine_two(cover, op_name, ra, rd, b)
                }
                _ => Ok(None),
            },
            (Item::Log(la), other) | (other, Item::Log(la)) => {
                let super::Log::Rat(ra) = la.as_ref() else {
                    return Ok(None);
                };
                let Some(c) = plain_const_value(other, b)? else {
                    return Ok(None);
                };
                alg_domain_cuts(cover, other, b)?;
                let rc = ra.constant_like(c, b)?;
                if matches!(a, Item::Log(_)) {
                    Self::combine_two(cover, op_name, ra, &rc, b)
                } else {
                    Self::combine_two(cover, op_name, &rc, ra, b)
                }
            }
            _ => Ok(None),
        }
    }
}

pub(in crate::lower) fn try_const_base_power(
    cover: &mut Cover,
    base: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if !is_algebraic(base) {
        return Ok(None);
    }
    match classify_const_base(base, b)? {
        ConstBaseKind::Invalid => Err(Error::Unsupported("non-positive exponential base")),
        ConstBaseKind::One => {
            if is_algebraic(exponent) || matches!(exponent, Item::Log(_)) {
                let one = const_alg(Q::one());
                return Ok(Some(cover.require(&one, &[base, exponent], b)?));
            }
            Ok(None)
        }
        ConstBaseKind::PrimPower(r, p, q) => {
            if let Item::Log(lg) = exponent {
                return match lg.as_ref() {
                    super::Log::Rat(lr) => lr.try_exp_collapse(cover, base, &r, p, q, b),
                    super::Log::Prod(_) => Ok(None),
                };
            }
            if !is_algebraic(exponent) {
                return Ok(None);
            }
            alg_domain_cuts(cover, base, b)?;
            let scale = Q::ratio(p, i64::from(q))?;
            let scaled = alg_scale(cover, exponent, &scale, b)?;
            Ok(Some(super::super::exp::Exp::from_const_base(
                cover, &r, &scaled, b,
            )?))
        }
        ConstBaseKind::Other => Ok(None),
    }
}
