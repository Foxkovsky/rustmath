//! Base matching and binary combination for `SameBase`.
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Poly, Q, Result};
use super::{Branch, BranchOut, MAX_DEGREE, MAX_INDEX, SameBase, unit_monomial};
use malachite::base::num::arithmetic::traits::{Gcd, Lcm};
use math_kernel::op;

#[derive(Clone, Copy)]
enum BaseRelation {
    Direct,
    Reciprocal,
}

pub(super) fn branch_from_signed(
    sign: i8,
    scale: &Q,
    exp: i32,
    b: &mut Budget,
) -> Result<Option<Branch>> {
    if sign == 0 {
        return Ok(None);
    }
    let coeff = if sign < 0 { scale.neg() } else { scale.clone() };
    Ok(Some(Branch::monomial(coeff, exp, b)?))
}

fn poly_pow_small(p: &Poly, m: usize, b: &mut Budget) -> Result<Poly> {
    if m == 1 {
        Ok(p.clone())
    } else {
        p.pow(m as u64, b)
    }
}

fn match_base(
    base: &Fraction,
    other: &Fraction,
    b: &mut Budget,
) -> Result<Option<(Q, BaseRelation, u32)>> {
    let (a1, b1) = (base.numerator(), base.denominator());
    let (a2, b2) = (other.numerator(), other.denominator());
    let (Some(l1), Some(l2)) = (a1.leading(), a2.leading()) else {
        return Ok(None);
    };
    if a1.is_constant() && b1.is_constant() {
        return (a2.is_constant() && b2.is_constant())
            .then(|| Ok((l2.div(l1, b)?, BaseRelation::Direct, 1)))
            .transpose();
    }
    let (da1, db1) = (a1.degree().unwrap_or(0), b1.degree().unwrap_or(0));
    let (da2, db2) = (a2.degree().unwrap_or(0), b2.degree().unwrap_or(0));
    let m_dir = da2
        .checked_div(da1)
        .or_else(|| db2.checked_div(db1))
        .unwrap_or(0);
    if (1..=MAX_DEGREE).contains(&m_dir)
        && da2 == m_dir * da1
        && db2 == m_dir * db1
        && *b2 == poly_pow_small(b1, m_dir, b)?
    {
        let c = l2.div(&l1.pow(m_dir as i64, b)?, b)?;
        if *a2 == poly_pow_small(a1, m_dir, b)?.scale(&c, b)? {
            return Ok(Some((c, BaseRelation::Direct, m_dir as u32)));
        }
    }
    let m_rec = db2
        .checked_div(da1)
        .or_else(|| da2.checked_div(db1))
        .unwrap_or(0);
    if (1..=MAX_DEGREE).contains(&m_rec) && db2 == m_rec * da1 && da2 == m_rec * db1 {
        let l1_m = l1.pow(m_rec as i64, b)?;
        if poly_pow_small(a1, m_rec, b)? == b2.scale(&l1_m, b)?
            && *a2 == poly_pow_small(b1, m_rec, b)?.scale(l2, b)?
        {
            return Ok(Some((
                l1_m.mul(l2, b)?,
                BaseRelation::Reciprocal,
                m_rec as u32,
            )));
        }
    }
    Ok(None)
}

fn apply_form_const(form: Form, c: &Q, b: &mut Budget) -> Result<Option<Option<Q>>> {
    if c.is_zero() {
        return Ok(Some(Some(Q::zero())));
    }
    let s = if c.sign().is_lt() {
        form.signs[0]
    } else {
        form.signs[1]
    };
    if s == 0 {
        return Ok(Some(None));
    }
    let Some(root) = c.abs().exact_root(u64::from(form.b), b)? else {
        return Ok(None);
    };
    let val = root.pow(i64::from(form.a), b)?;
    Ok(Some(Some(if s < 0 { val.neg() } else { val })))
}

fn eval_zero_op(op: &str, l: Option<Q>, r: Option<Q>, b: &mut Budget) -> Result<Option<Q>> {
    let (Some(a), Some(d)) = (l, r) else {
        return Ok(None);
    };
    match op {
        op::ADD => Ok(Some(a.add(&d, b)?)),
        op::SUB => Ok(Some(a.sub(&d, b)?)),
        op::MUL => Ok(Some(a.mul(&d, b)?)),
        op::DIV => (!d.is_zero()).then(|| a.div(&d, b)).transpose(),
        _ => Err(Error::Unsupported("unsupported zero-branch op")),
    }
}

fn transform_branch(
    br: &Branch,
    root: &Q,
    stretch: usize,
    rel: BaseRelation,
    b: &mut Budget,
) -> Result<BranchOut> {
    let eval_poly = |p: &Poly, b: &mut Budget| -> Result<Option<(Poly, usize)>> {
        let d = p.degree().unwrap_or(0);
        if d.saturating_mul(stretch) > MAX_DEGREE {
            return Ok(None);
        }
        let mut r_pow = Q::one();
        let mut cs = vec![Q::zero(); d * stretch + 1];
        for (i, c) in p.coefficients().iter().enumerate() {
            if !c.is_zero() {
                let idx = match rel {
                    BaseRelation::Direct => i * stretch,
                    BaseRelation::Reciprocal => (d - i) * stretch,
                };
                cs[idx] = c.mul(&r_pow, b)?;
            }
            if i < d {
                r_pow = r_pow.mul(root, b)?;
            }
        }
        Ok(Some((Poly::from_coefficients(cs), d * stretch)))
    };
    let (Some((mut num, dn)), Some((mut den, dd))) =
        (eval_poly(&br.num, b)?, eval_poly(&br.den, b)?)
    else {
        return Ok(BranchOut::TooComplex);
    };
    if matches!(rel, BaseRelation::Reciprocal) {
        if dd > dn {
            num = num.mul(&unit_monomial(dd - dn), b)?;
        } else if dn > dd {
            den = den.mul(&unit_monomial(dn - dd), b)?;
        }
    }
    let mut guards = Vec::new();
    for g in &br.guards {
        let Some((gp, _)) = eval_poly(g, b)? else {
            return Ok(BranchOut::TooComplex);
        };
        if !Branch::push_guard(&mut guards, &gp, b)? {
            return Ok(BranchOut::Undefined);
        }
    }
    Branch::normalize(num, den, guards, b)
}

type Aligned = (u32, Option<Branch>, Option<Branch>, Option<Q>);

fn aligned_index_exp(
    self_index: u32,
    form_num: u32,
    form_den: u32,
    power: u32,
) -> Option<(u32, i32)> {
    let raw_num = u64::from(form_num).checked_mul(u64::from(power))?;
    let g = raw_num.gcd(u64::from(form_den));
    let den_red_u64 = u64::from(form_den) / g;
    if den_red_u64 > u64::from(MAX_INDEX) {
        return None;
    }
    let den_red = den_red_u64 as u32;
    let next_k = self_index.lcm(den_red);
    if next_k > MAX_INDEX {
        return None;
    }
    let raw_exp = (raw_num / g).checked_mul(u64::from(next_k / den_red))?;
    if usize::try_from(raw_exp).unwrap_or(usize::MAX) > MAX_DEGREE {
        return None;
    }
    Some((next_k, i32::try_from(raw_exp).ok()?))
}

impl SameBase {
    fn align_value(&self, form: Form, f: &Fraction, b: &mut Budget) -> Result<Option<Aligned>> {
        if f.nowhere() {
            return Ok(Some((self.index, None, None, None)));
        }
        if form == Form::PLAIN {
            return Ok(self
                .embed_plain(f, b)?
                .map(|(p, n, z)| (self.index, p, n, z)));
        }
        if let Some(c) = f.as_scalar(b)?
            && let Some(val) = apply_form_const(form, &c, b)?
        {
            let br = val.clone().map(Branch::constant);
            return Ok(Some((self.index, br.clone(), br, val)));
        }
        let Some((c, rel, power)) = match_base(&self.base, f, b)? else {
            return Ok(None);
        };
        let Some((next_k, exp_pos)) = aligned_index_exp(self.index, form.a, form.b, power) else {
            return Ok(None);
        };
        let Some(root) = c.abs().exact_root(u64::from(form.b), b)? else {
            return Ok(None);
        };
        let scale = root.pow(i64::from(form.a), b)?;
        let exp = match rel {
            BaseRelation::Direct => exp_pos,
            BaseRelation::Reciprocal => -exp_pos,
        };
        let pos_sign = if c.sign().is_gt() {
            form.signs[1]
        } else {
            form.signs[0]
        };
        let neg_sign = if c.sign().is_gt() == power.is_multiple_of(2) {
            form.signs[1]
        } else {
            form.signs[0]
        };
        let pos = branch_from_signed(pos_sign, &scale, exp, b)?;
        let neg = branch_from_signed(neg_sign, &scale, exp, b)?;
        let zero = matches!(rel, BaseRelation::Direct).then(Q::zero);
        Ok(Some((next_k, pos, neg, zero)))
    }

    fn align_other(&self, other: &Self, b: &mut Budget) -> Result<Option<Aligned>> {
        let Some((c, rel, power)) = match_base(&self.base, &other.base, b)? else {
            return Ok(None);
        };
        let g = power.gcd(other.index);
        let eff_k = other.index / g;
        if eff_k > MAX_INDEX {
            return Ok(None);
        }
        let next_k = self.index.lcm(eff_k);
        if next_k > MAX_INDEX {
            return Ok(None);
        }
        let Some(stretch) = ((next_k / eff_k) as usize).checked_mul((power / g) as usize) else {
            return Ok(None);
        };
        let Some(root) = c.abs().exact_root(u64::from(other.index), b)? else {
            return Ok(None);
        };
        let map_br = |slot: &Option<Branch>, b: &mut Budget| -> Result<Option<Option<Branch>>> {
            let Some(br) = slot else {
                return Ok(Some(None));
            };
            match transform_branch(br, &root, stretch, rel, b)? {
                BranchOut::Ok(v) => Ok(Some(Some(v))),
                BranchOut::Undefined => Ok(Some(None)),
                BranchOut::TooComplex => Ok(None),
            }
        };
        let src_pos = if c.sign().is_gt() {
            &other.pos
        } else {
            &other.neg
        };
        let src_neg = if c.sign().is_gt() == power.is_multiple_of(2) {
            &other.pos
        } else {
            &other.neg
        };
        let (Some(pos), Some(neg)) = (map_br(src_pos, b)?, map_br(src_neg, b)?) else {
            return Ok(None);
        };
        let zero = match rel {
            BaseRelation::Direct => other.zero.clone(),
            BaseRelation::Reciprocal => None,
        };
        Ok(Some((next_k, pos, neg, zero)))
    }

    fn merge_with(
        self,
        op: &str,
        next_k: u32,
        r_pos: Option<Branch>,
        r_neg: Option<Branch>,
        r_zero: Option<Q>,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let factor = next_k / self.index;
        let l_pos = match self.pos {
            Some(br) => match br.rescale(factor, b)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let l_neg = match self.neg {
            Some(br) => match br.rescale(factor, b)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let pos = match (l_pos, r_pos) {
            (Some(a), Some(d)) => match a.combine(op, d, b)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            },
            _ => None,
        };
        let neg = match (l_neg, r_neg) {
            (Some(a), Some(d)) => match a.combine(op, d, b)? {
                BranchOut::Ok(v) => Some(v),
                BranchOut::Undefined => None,
                BranchOut::TooComplex => return Ok(None),
            },
            _ => None,
        };
        let zero = eval_zero_op(op, self.zero, r_zero, b)?;
        Ok(Some(Self {
            base: self.base,
            index: next_k,
            pos,
            neg,
            zero,
        }))
    }

    fn merge_from_left(
        &self,
        op: &str,
        next_k: u32,
        l_pos: Option<Branch>,
        l_neg: Option<Branch>,
        l_zero: Option<Q>,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let factor = next_k / self.index;
        let r_pos = match &self.pos {
            Some(br) => match br.rescale(factor, b)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let r_neg = match &self.neg {
            Some(br) => match br.rescale(factor, b)? {
                Some(v) => Some(v),
                None => return Ok(None),
            },
            None => None,
        };
        let left = Self {
            base: self.base.duplicate(b)?,
            index: next_k,
            pos: l_pos,
            neg: l_neg,
            zero: l_zero,
        };
        left.merge_with(op, next_k, r_pos, r_neg, self.zero.clone(), b)
    }
}

impl Cover {
    fn try_same_base_values(
        &mut self,
        op: &str,
        fa: Form,
        ha: &Fraction,
        fd: Form,
        hd: &Fraction,
        b: &mut Budget,
    ) -> Result<Option<SameBase>> {
        if fa.b == 1 && fd.b == 1 {
            return Ok(None);
        }
        self.domain(ha, b)?;
        self.domain(hd, b)?;
        let try_primary = |left_first: bool, b: &mut Budget| -> Result<Option<SameBase>> {
            if left_first {
                let Some(sb) = SameBase::from_value(fa, ha, b)? else {
                    return Ok(None);
                };
                let Some((k, p, n, z)) = sb.align_value(fd, hd, b)? else {
                    return Ok(None);
                };
                sb.merge_with(op, k, p, n, z, b)
            } else {
                let Some(sb) = SameBase::from_value(fd, hd, b)? else {
                    return Ok(None);
                };
                let Some((k, lp, ln, lz)) = sb.align_value(fa, ha, b)? else {
                    return Ok(None);
                };
                sb.merge_from_left(op, k, lp, ln, lz, b)
            }
        };
        let left_primary = fa.b > 1
            && (fd.b == 1 || !(ha.numerator().is_constant() && ha.denominator().is_constant()));
        let mut out = try_primary(left_primary, b)?;
        if out.is_none() && fa.b > 1 && fd.b > 1 {
            out = try_primary(!left_primary, b)?;
        }
        if let Some(ref sb) = out
            && sb.index.is_power_of_two()
            && fa.b.is_power_of_two()
            && fd.b.is_power_of_two()
            && sb.pos.is_some()
            && sb.neg.is_some()
            && sb.pos != sb.neg
        {
            return Ok(None);
        }
        Ok(out)
    }

    pub(in super::super) fn try_same_base(
        &mut self,
        op: &str,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Option<SameBase>> {
        match (a, d) {
            (Item::SameBase(l), Item::SameBase(r)) => {
                if let Some((k, p, n, z)) = l.align_other(r, b)? {
                    return l.duplicate(b)?.merge_with(op, k, p, n, z, b);
                }
                let Some((k, lp, ln, lz)) = r.align_other(l, b)? else {
                    return Ok(None);
                };
                r.merge_from_left(op, k, lp, ln, lz, b)
            }
            (Item::SameBase(l), Item::Value(form, f)) => {
                self.domain(f, b)?;
                if let Some((k, p, n, z)) = l.align_value(*form, f, b)? {
                    return l.duplicate(b)?.merge_with(op, k, p, n, z, b);
                }
                if form.b > 1
                    && let Some(r) = SameBase::from_value(*form, f, b)?
                    && let Some((k, lp, ln, lz)) = r.align_other(l, b)?
                {
                    return r.merge_from_left(op, k, lp, ln, lz, b);
                }
                Ok(None)
            }
            (Item::Value(form, f), Item::SameBase(r)) => {
                self.domain(f, b)?;
                if let Some((k, lp, ln, lz)) = r.align_value(*form, f, b)? {
                    return r.merge_from_left(op, k, lp, ln, lz, b);
                }
                if form.b > 1
                    && let Some(l) = SameBase::from_value(*form, f, b)?
                    && let Some((k, p, n, z)) = l.align_other(r, b)?
                {
                    return l.merge_with(op, k, p, n, z, b);
                }
                Ok(None)
            }
            (Item::Value(fa, ha), Item::Value(fd, hd)) => {
                self.try_same_base_values(op, *fa, ha, *fd, hd, b)
            }
            _ => Ok(None),
        }
    }
}
