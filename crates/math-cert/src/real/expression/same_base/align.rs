//! Base matching and binary combination for `SameBase` in `math-cert`.
use super::super::super::arithmetic::{P, reduce};
use super::super::{CertError, Form, Meter, Op, Q, Result, Scalar, SignDomain, Value, restrict};
use super::branch::{Branch, BranchOut, poly_deg, unit_monomial};
use super::{MAX_DEGREE, MAX_INDEX, SameBase, rat_pow_signed};
use crate::poly_q;
use malachite_base::num::arithmetic::traits::Lcm;

#[derive(Clone, Copy)]
enum BaseRelation {
    Direct,
    Reciprocal,
}

pub(super) type Aligned = (u32, Option<Branch>, Option<Branch>, Option<Q>, Vec<bool>);

pub(super) fn branch_from_opt(
    sign: Option<i8>,
    scale: &Q,
    exp: i32,
    m: &mut Meter<'_>,
) -> Result<Option<Branch>> {
    let Some(s) = sign else {
        return Ok(None);
    };
    let coeff = if s < 0 { scale.neg() } else { scale.clone() };
    Branch::monomial(coeff, exp, m)
}

fn poly_pow_small(p: &[Q], k: usize, m: &mut Meter<'_>) -> Result<P> {
    if k == 1 {
        Ok(p.to_vec())
    } else {
        m.power(p, k as u32)
    }
}

fn match_base(
    a1: &[Q],
    b1: &[Q],
    a2: &[Q],
    b2: &[Q],
    m: &mut Meter<'_>,
) -> Result<Option<(Q, BaseRelation, u32)>> {
    let (Some(l1), Some(l2)) = (a1.last(), a2.last()) else {
        return Ok(None);
    };
    let bits = m.bits();
    if a1.len() <= 1 && b1.len() <= 1 {
        return (a2.len() <= 1 && b2.len() <= 1)
            .then(|| Ok((l2.checked_div(l1, bits)?, BaseRelation::Direct, 1)))
            .transpose();
    }
    let (da1, db1) = (poly_deg(a1), poly_deg(b1));
    let (da2, db2) = (poly_deg(a2), poly_deg(b2));
    let m_dir = da2
        .checked_div(da1)
        .or_else(|| db2.checked_div(db1))
        .unwrap_or(0);
    if (1..=MAX_DEGREE).contains(&m_dir)
        && da2 == m_dir * da1
        && db2 == m_dir * db1
        && b2 == poly_pow_small(b1, m_dir, m)?.as_slice()
    {
        let c = l2.checked_div(&l1.checked_pow(m_dir as u32, bits)?, bits)?;
        if poly_q::poly_scale(&c, &poly_pow_small(a1, m_dir, m)?, bits)? == a2 {
            return Ok(Some((c, BaseRelation::Direct, m_dir as u32)));
        }
    }
    let m_rec = db2
        .checked_div(da1)
        .or_else(|| da2.checked_div(db1))
        .unwrap_or(0);
    if (1..=MAX_DEGREE).contains(&m_rec) && db2 == m_rec * da1 && da2 == m_rec * db1 {
        let l1_m = l1.checked_pow(m_rec as u32, bits)?;
        if poly_q::poly_scale(&l1_m, b2, bits)? == poly_pow_small(a1, m_rec, m)?
            && poly_q::poly_scale(l2, &poly_pow_small(b1, m_rec, m)?, bits)? == a2
        {
            return Ok(Some((
                l1_m.checked_mul(l2, bits)?,
                BaseRelation::Reciprocal,
                m_rec as u32,
            )));
        }
    }
    Ok(None)
}

fn apply_form_const(form: Form, c: &Q, m: &mut Meter<'_>) -> Result<Option<Option<Q>>> {
    if c.is_zero() {
        return Ok(Some(Some(Q::zero())));
    }
    let sign = if c.sign_i8() < 0 {
        form.below
    } else {
        form.above
    };
    let Some(s) = sign else {
        return Ok(Some(None));
    };
    let Some(root) = c.root_magnitude(form.den) else {
        return Ok(None);
    };
    let val = root.checked_pow(form.num, m.bits())?;
    Ok(Some(Some(if s < 0 { val.neg() } else { val })))
}

fn eval_zero_op(op: Op, l: Option<Q>, r: Option<Q>, m: &mut Meter<'_>) -> Result<Option<Q>> {
    let (Some(a), Some(d)) = (l, r) else {
        return Ok(None);
    };
    let bits = m.bits();
    match op {
        Op::Add => Ok(Some(a.checked_add(&d, bits)?)),
        Op::Subtract => Ok(Some(a.checked_sub(&d, bits)?)),
        Op::Multiply => Ok(Some(a.checked_mul(&d, bits)?)),
        Op::Divide => (!d.is_zero()).then(|| a.checked_div(&d, bits)).transpose(),
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn transform_branch(
    br: &Branch,
    root: &Q,
    stretch: usize,
    rel: BaseRelation,
    m: &mut Meter<'_>,
) -> Result<BranchOut> {
    let bits = m.bits();
    let eval_poly = |p: &[Q], m: &mut Meter<'_>| -> Result<Option<(P, usize)>> {
        if p.is_empty() {
            return Ok(Some((vec![], 0)));
        }
        let d = poly_deg(p);
        if d.saturating_mul(stretch) > MAX_DEGREE {
            return Ok(None);
        }
        let len = d * stretch + 1;
        m.coefficients(len)?;
        let mut r_pow = Q::one();
        let mut cs = vec![Q::zero(); len];
        for (i, c) in p.iter().enumerate() {
            if !c.is_zero() {
                let idx = match rel {
                    BaseRelation::Direct => i * stretch,
                    BaseRelation::Reciprocal => (d - i) * stretch,
                };
                cs[idx] = c.checked_mul(&r_pow, bits)?;
            }
            if i < d {
                r_pow = r_pow.checked_mul(root, bits)?;
            }
        }
        Ok(Some((poly_q::trim_zeros(cs), d * stretch)))
    };
    let (Some((mut num, dn)), Some((mut den, dd))) =
        (eval_poly(&br.num, m)?, eval_poly(&br.den, m)?)
    else {
        return Ok(BranchOut::TooComplex);
    };
    if matches!(rel, BaseRelation::Reciprocal) {
        if dd > dn {
            num = m.product(&num, &unit_monomial(dd - dn))?;
        } else if dn > dd {
            den = m.product(&den, &unit_monomial(dn - dd))?;
        }
    }
    let mut guards = Vec::new();
    for g in &br.guards {
        let Some((gp, _)) = eval_poly(g, m)? else {
            return Ok(BranchOut::TooComplex);
        };
        if !Branch::push_guard(&mut guards, &gp, m)? {
            return Ok(BranchOut::Undefined);
        }
    }
    Branch::normalize(num, den, guards, m)
}

fn scalar_valid(s: &Scalar, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<bool>> {
    let mut valid = s.valid.clone();
    restrict(&mut valid, &line.signs(&s.q, m)?);
    Ok(valid)
}

impl SameBase {
    fn align_scalar(
        &self,
        s: &Scalar,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Aligned>> {
        let valid = scalar_valid(s, line, m)?;
        if s.q.is_empty() {
            return Ok(Some((self.index, None, None, None, valid)));
        }
        if s.form == Form::PLAIN {
            return self.embed_plain(s, valid, m);
        }
        let (a2, b2) = if s.p.is_empty() {
            (vec![], vec![Q::one()])
        } else {
            reduce(&s.p, &s.q, m)?
        };
        if a2.len() <= 1 && b2.len() == 1 {
            let c = a2
                .first()
                .cloned()
                .unwrap_or_else(Q::zero)
                .checked_div(&b2[0], m.bits())?;
            if let Some(val) = apply_form_const(s.form, &c, m)? {
                let br = val.clone().map(Branch::constant);
                return Ok(Some((self.index, br.clone(), br, val, valid)));
            }
        }
        let Some((c, rel, power)) = match_base(&self.base_num, &self.base_den, &a2, &b2, m)? else {
            return Ok(None);
        };
        let (Some(root), next_k) = (c.root_magnitude(s.form.den), self.index.lcm(s.form.den))
        else {
            return Ok(None);
        };
        let raw_e = u64::from(s.form.num) * u64::from(power) * u64::from(next_k / s.form.den);
        if next_k > MAX_INDEX || raw_e as usize > MAX_DEGREE {
            return Ok(None);
        }
        let scale = rat_pow_signed(&root, i64::from(s.form.num), m)?;
        let exp = match rel {
            BaseRelation::Direct => raw_e as i32,
            BaseRelation::Reciprocal => -(raw_e as i32),
        };
        let (c_pos, even) = (c.sign_i8() > 0, power.is_multiple_of(2));
        let pick = |same: bool| if same { s.form.above } else { s.form.below };
        let pos = branch_from_opt(pick(c_pos), &scale, exp, m)?;
        let neg = branch_from_opt(pick(c_pos == even), &scale, exp, m)?;
        let zero = matches!(rel, BaseRelation::Direct).then(Q::zero);
        Ok(Some((next_k, pos, neg, zero, valid)))
    }

    fn align_other(&self, other: &Self, m: &mut Meter<'_>) -> Result<Option<Aligned>> {
        let Some((c, rel, power)) = match_base(
            &self.base_num,
            &self.base_den,
            &other.base_num,
            &other.base_den,
            m,
        )?
        else {
            return Ok(None);
        };
        let Some(root) = c.root_magnitude(other.index) else {
            return Ok(None);
        };
        let next_k = self.index.lcm(other.index);
        if next_k > MAX_INDEX {
            return Ok(None);
        }
        let stretch = ((next_k / other.index) as usize).saturating_mul(power as usize);
        let map_br = |slot: &Option<Branch>, m: &mut Meter<'_>| -> Result<Option<Option<Branch>>> {
            let Some(br) = slot else {
                return Ok(Some(None));
            };
            match transform_branch(br, &root, stretch, rel, m)? {
                BranchOut::Ok(v) => Ok(Some(Some(v))),
                BranchOut::Undefined => Ok(Some(None)),
                BranchOut::TooComplex => Ok(None),
            }
        };
        let src_p = if c.sign_i8() > 0 {
            &other.pos
        } else {
            &other.neg
        };
        let src_n = if (c.sign_i8() > 0) == power.is_multiple_of(2) {
            &other.pos
        } else {
            &other.neg
        };
        let (Some(pos), Some(neg)) = (map_br(src_p, m)?, map_br(src_n, m)?) else {
            return Ok(None);
        };
        let zero = match rel {
            BaseRelation::Direct => other.zero.clone(),
            BaseRelation::Reciprocal => None,
        };
        Ok(Some((next_k, pos, neg, zero, other.valid.clone())))
    }

    #[allow(clippy::too_many_arguments)]
    fn merge_with(
        mut self,
        op: Op,
        next_k: u32,
        r_pos: Option<Branch>,
        r_neg: Option<Branch>,
        r_zero: Option<Q>,
        r_valid: Vec<bool>,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let factor = next_k / self.index;
        let l_pos = match self.pos {
            Some(br) => match br.rescale(factor, m)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let l_neg = match self.neg {
            Some(br) => match br.rescale(factor, m)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let pos = match (l_pos, r_pos) {
            (Some(a), Some(d)) => match a.combine(op, d, m)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            },
            _ => None,
        };
        let neg = match (l_neg, r_neg) {
            (Some(a), Some(d)) => match a.combine(op, d, m)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            },
            _ => None,
        };
        for (v, rv) in self.valid.iter_mut().zip(r_valid) {
            *v &= rv;
        }
        let zero = eval_zero_op(op, self.zero, r_zero, m)?;
        Ok(Some(Self {
            base_num: self.base_num,
            base_den: self.base_den,
            index: next_k,
            pos,
            neg,
            zero,
            valid: self.valid,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    fn merge_from_left(
        &self,
        op: Op,
        next_k: u32,
        l_pos: Option<Branch>,
        l_neg: Option<Branch>,
        l_zero: Option<Q>,
        l_valid: Vec<bool>,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let factor = next_k / self.index;
        let r_pos = match &self.pos {
            Some(br) => match br.rescale(factor, m)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let r_neg = match &self.neg {
            Some(br) => match br.rescale(factor, m)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let left = Self {
            base_num: self.base_num.clone(),
            base_den: self.base_den.clone(),
            index: next_k,
            pos: l_pos,
            neg: l_neg,
            zero: l_zero,
            valid: l_valid,
        };
        left.merge_with(
            op,
            next_k,
            r_pos,
            r_neg,
            self.zero.clone(),
            self.valid.clone(),
            m,
        )
    }
}

fn try_binary_scalars(
    op: Op,
    x: &Scalar,
    y: &Scalar,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<SameBase>> {
    if x.form.den == 1 && y.form.den == 1 {
        return Ok(None);
    }
    let try_primary = |left_first: bool, m: &mut Meter<'_>| -> Result<Option<SameBase>> {
        if left_first {
            let Some(sb) = SameBase::from_scalar(x, line, m)? else {
                return Ok(None);
            };
            let Some((k, p, n, z, v)) = sb.align_scalar(y, line, m)? else {
                return Ok(None);
            };
            sb.merge_with(op, k, p, n, z, v, m)
        } else {
            let Some(sb) = SameBase::from_scalar(y, line, m)? else {
                return Ok(None);
            };
            let Some((k, lp, ln, lz, lv)) = sb.align_scalar(x, line, m)? else {
                return Ok(None);
            };
            sb.merge_from_left(op, k, lp, ln, lz, lv, m)
        }
    };
    let x_const = x.p.len() <= 1 && x.q.len() <= 1;
    let left_primary = x.form.den > 1 && (y.form.den == 1 || !x_const);
    let mut out = try_primary(left_primary, m)?;
    if out.is_none() && x.form.den > 1 && y.form.den > 1 {
        out = try_primary(!left_primary, m)?;
    }
    if let Some(ref sb) = out
        && sb.index.is_power_of_two()
        && x.form.den.is_power_of_two()
        && y.form.den.is_power_of_two()
        && sb.pos.is_some()
        && sb.neg.is_some()
        && sb.pos != sb.neg
    {
        return Ok(None);
    }
    Ok(out)
}

pub(in super::super) fn try_binary(
    op: Op,
    a: &Value,
    d: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<SameBase>> {
    match (a, d) {
        (Value::SameBase(l), Value::SameBase(r)) => {
            if let Some((k, p, n, z, v)) = l.align_other(r, m)? {
                return l.duplicate(m)?.merge_with(op, k, p, n, z, v, m);
            }
            let Some((k, lp, ln, lz, lv)) = r.align_other(l, m)? else {
                return Ok(None);
            };
            r.merge_from_left(op, k, lp, ln, lz, lv, m)
        }
        (Value::SameBase(l), Value::Scalar(s)) => {
            if let Some((k, p, n, z, v)) = l.align_scalar(s, line, m)? {
                return l.duplicate(m)?.merge_with(op, k, p, n, z, v, m);
            }
            if s.form.den > 1
                && let Some(r) = SameBase::from_scalar(s, line, m)?
                && let Some((k, lp, ln, lz, lv)) = r.align_other(l, m)?
            {
                return r.merge_from_left(op, k, lp, ln, lz, lv, m);
            }
            Ok(None)
        }
        (Value::Scalar(s), Value::SameBase(r)) => {
            if let Some((k, lp, ln, lz, lv)) = r.align_scalar(s, line, m)? {
                return r.merge_from_left(op, k, lp, ln, lz, lv, m);
            }
            if s.form.den > 1
                && let Some(l) = SameBase::from_scalar(s, line, m)?
                && let Some((k, p, n, z, v)) = l.align_other(r, m)?
            {
                return l.merge_with(op, k, p, n, z, v, m);
            }
            Ok(None)
        }
        (Value::Scalar(x), Value::Scalar(y)) => try_binary_scalars(op, x, y, line, m),
        _ => Ok(None),
    }
}
