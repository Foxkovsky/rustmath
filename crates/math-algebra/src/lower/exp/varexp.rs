//! Checked variable-base exponentials `base^{exp}` on the strict school domain
//! `base(x) > 0` in `math-algebra`.
//!
//! Strictly positive on its defined domain; scaling, negation, and products
//! with other families live in `Factored` (`exact = true`).
use super::super::{Budget, Cover, Error, Item, Q, Result};
use super::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_algebraic,
    is_exp_operand, plain_const_value, strict_const,
};
use super::poly::{exact_log_int, primitive_base};
use super::{Exp, Factored};
use math_kernel::op;

#[derive(Debug)]
pub(in crate::lower) struct VarExp {
    pub(super) base: Box<Item>,
    pub(super) exp: Box<Item>,
}

pub(super) fn is_same_item(cover: &mut Cover, a: &Item, d: &Item, b: &mut Budget) -> Result<bool> {
    let Ok(diff) = alg_binary(cover, op::SUB, a, d, b) else {
        return Ok(false);
    };
    Ok(alg_constant_value(&diff, b)?.is_some_and(|c| c.is_zero()))
}

fn extract_scaled_varexp(item: &Item, b: &mut Budget) -> Result<Option<(Q, VarExp, Vec<Item>)>> {
    if let Item::VarExp(v) = item {
        return Ok(Some((Q::one(), v.duplicate(b)?, Vec::new())));
    }
    let Item::Factored(f) = item else {
        return Ok(None);
    };
    if !f.exact || f.invalid || f.sign == 0 || !f.guards.is_empty() {
        return Ok(None);
    }
    if f.num.iter().chain(&f.den).any(|(_, even)| *even) {
        return Ok(None);
    }
    let mut scale = Q::from(i64::from(f.sign));
    let mut found: Option<VarExp> = None;
    let mut extra_dom = Vec::new();
    for (part, _) in &f.num {
        if let Item::VarExp(v) = part {
            if found.is_some() {
                return Ok(None);
            }
            found = Some(v.duplicate(b)?);
        } else if let Some(c) = plain_const_value(part, b)?
            && !c.is_zero()
        {
            scale = scale.mul(&c, b)?;
            extra_dom.push(copy_alg(part, b)?);
        } else {
            return Ok(None);
        }
    }
    for (part, _) in &f.den {
        if let Some(c) = plain_const_value(part, b)?
            && !c.is_zero()
        {
            scale = scale.div(&c, b)?;
            extra_dom.push(copy_alg(part, b)?);
        } else {
            return Ok(None);
        }
    }
    Ok(found.map(|v| (scale, v, extra_dom)))
}

fn extract_scaled_exp(item: &Item, b: &mut Budget) -> Result<Option<(Q, Exp, Vec<Item>)>> {
    if let Item::Exp(e) = item
        && e.is_monomial()
        && !e.invalid
    {
        let c = e.num.coefficient(0).div(&e.den.coefficient(0), b)?;
        return Ok(Some((c, e.duplicate(b)?, Vec::new())));
    }
    let Item::Factored(f) = item else {
        return Ok(None);
    };
    if !f.exact
        || f.invalid
        || f.sign == 0
        || !f.den.is_empty()
        || !f.guards.is_empty()
        || f.num.iter().any(|(_, even)| *even)
    {
        return Ok(None);
    }
    let mut scale = Q::from(i64::from(f.sign));
    let mut found: Option<Exp> = None;
    let mut extra_dom = Vec::new();
    for (part, _) in &f.num {
        if let Item::Exp(e) = part
            && e.is_monomial()
            && !e.invalid
        {
            if found.is_some() {
                return Ok(None);
            }
            let c = e.num.coefficient(0).div(&e.den.coefficient(0), b)?;
            scale = scale.mul(&c, b)?;
            found = Some(e.duplicate(b)?);
        } else if let Some(c) = plain_const_value(part, b)? {
            if c.is_zero() {
                return Ok(None);
            }
            scale = scale.mul(&c, b)?;
            extra_dom.push(copy_alg(part, b)?);
        } else {
            return Ok(None);
        }
    }
    Ok(found.map(|e| (scale, e, extra_dom)))
}

fn pick_log_base(
    k: &Q,
    lhs_exp: &Item,
    rhs: Option<(&Item, &Item)>,
    b: &mut Budget,
) -> Result<Option<Q>> {
    if !k.is_one() {
        return Ok(primitive_base(k, b)?.map(|(r, _)| r));
    }
    if let Some((rb, _)) = rhs
        && let Some(c) = strict_const(rb, b)?
        && c.sign().is_gt()
        && !c.is_one()
    {
        return Ok(primitive_base(&c, b)?.map(|(r, _)| r));
    }
    let prim_of = |x: &Item| -> Option<Q> {
        let Item::Log(l) = x else { return None };
        let super::super::logarithm::Log::Rat(lr) = l.as_ref() else {
            return None;
        };
        match &lr.base {
            super::super::logarithm::LogBase::Prim(r) => Some(r.clone()),
            _ => None,
        }
    };
    if let Some(r) = prim_of(lhs_exp) {
        return Ok(Some(r));
    }
    if let Some((_, re)) = rhs
        && let Some(r) = prim_of(re)
    {
        return Ok(Some(r));
    }
    Ok(Some(Q::from(2)))
}

fn compare_via_log(
    cover: &mut Cover,
    v1: &VarExp,
    k: &Q,
    rhs: Option<(&Item, &Item)>,
    b: &mut Budget,
) -> Result<()> {
    let Some(r) = pick_log_base(k, &v1.exp, rhs, b)? else {
        return Err(Error::Unsupported("incommensurate variable-base level"));
    };
    if r <= Q::one() {
        return Err(Error::Unsupported("variable-base log base must exceed 1"));
    }
    let Some(m_k) = exact_log_int(k, &r, b)? else {
        return Err(Error::Unsupported("incommensurate variable-base level"));
    };
    let r_item = const_alg(r);
    let l_log = cover.logarithm(&v1.base, Some(&r_item), b)?;
    let lhs_side = alg_binary(cover, op::MUL, &v1.exp, &l_log, b)?;
    let rhs_side = match rhs {
        None => const_alg(Q::from(m_k)),
        Some((rb, re)) => {
            let r_log = cover.logarithm(rb, Some(&r_item), b)?;
            let term = alg_binary(cover, op::MUL, re, &r_log, b)?;
            if m_k == 0 {
                term
            } else {
                alg_binary(cover, op::ADD, &term, &const_alg(Q::from(m_k)), b)?
            }
        }
    };
    cover.compare(&lhs_side, &rhs_side, b)
}

fn compare_against_const(cover: &mut Cover, v1: &VarExp, k: &Q, b: &mut Budget) -> Result<()> {
    if !k.sign().is_gt() {
        return Ok(());
    }
    if k.is_one() {
        cover.compare(&v1.base, &const_alg(Q::one()), b)?;
        return cover.compare(&v1.exp, &const_alg(Q::zero()), b);
    }
    compare_via_log(cover, v1, k, None, b)
}

impl VarExp {
    pub(in crate::lower) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            base: Box::new(copy_alg(&self.base, b)?),
            exp: Box::new(copy_alg(&self.exp, b)?),
        })
    }

    pub(super) fn from_power(
        cover: &mut Cover,
        base: &Item,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if !is_algebraic(base) || !is_exp_operand(exponent) {
            return Err(Error::Unsupported("variable-base exponential"));
        }
        if let Some(res) = super::super::logarithm::try_var_log_collapse(cover, base, exponent, b)?
        {
            return Ok(res);
        }
        if let Some(res) = super::super::logarithm::try_var_log_base_swap(cover, base, exponent, b)?
        {
            return Ok(res);
        }
        cover.needs_sign_domain = true;
        cover.compare(base, &const_alg(Q::zero()), b)?;
        alg_domain_cuts(cover, base, b)?;
        alg_domain_cuts(cover, exponent, b)?;
        Ok(Item::VarExp(Box::new(Self {
            base: Box::new(copy_alg(base, b)?),
            exp: Box::new(copy_alg(exponent, b)?),
        })))
    }

    pub(in crate::lower) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        cover.compare(&self.base, &const_alg(Q::zero()), b)?;
        alg_domain_cuts(cover, &self.base, b)?;
        alg_domain_cuts(cover, &self.exp, b)
    }

    pub(super) fn power_item(
        &self,
        cover: &mut Cover,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        self.domain_cuts(cover, b)?;
        alg_domain_cuts(cover, exponent, b)?;
        if let Some(c) = alg_constant_value(exponent, b)?
            && c.is_zero()
        {
            return Ok(const_alg(Q::one()));
        }
        if !is_exp_operand(exponent) {
            return Err(Error::Unsupported("variable-base power exponent"));
        }
        let prod = alg_binary(cover, op::MUL, &self.exp, exponent, b)?;
        if !is_exp_operand(&prod) {
            return Err(Error::Unsupported("variable-base power nesting limit"));
        }
        Ok(Item::VarExp(Box::new(Self {
            base: Box::new(copy_alg(&self.base, b)?),
            exp: Box::new(prod),
        })))
    }

    pub(in crate::lower) fn combine(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if matches!(name, op::MUL | op::DIV)
            && let (Item::VarExp(a), Item::VarExp(d)) = (lhs, rhs)
            && is_same_item(cover, &a.base, &d.base, b)?
        {
            let op_e = if name == op::DIV { op::SUB } else { op::ADD };
            if let Ok(next_exp) = alg_binary(cover, op_e, &a.exp, &d.exp, b)
                && is_exp_operand(&next_exp)
            {
                a.domain_cuts(cover, b)?;
                d.domain_cuts(cover, b)?;
                return Ok(Item::VarExp(Box::new(Self {
                    base: Box::new(copy_alg(&a.base, b)?),
                    exp: Box::new(next_exp),
                })));
            }
        }
        if matches!(name, op::MUL | op::DIV) {
            return Ok(Item::Factored(Box::new(Factored::combine(
                name, lhs, rhs, b,
            )?)));
        }
        if matches!(name, op::ADD | op::SUB) {
            return super::LinCombo::combine(cover, name, lhs, rhs, b);
        }
        Err(Error::Unsupported("incompatible variable-base exponential"))
    }

    pub(in crate::lower) fn try_compare(
        cover: &mut Cover,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Option<()>> {
        if let Some((s1, v1, dom1)) = extract_scaled_varexp(a, b)? {
            for x in &dom1 {
                alg_domain_cuts(cover, x, b)?;
            }
            Self::compare_scaled(cover, &s1, &v1, d, b)?;
            return Ok(Some(()));
        }
        if let Some((s2, v2, dom2)) = extract_scaled_varexp(d, b)? {
            for x in &dom2 {
                alg_domain_cuts(cover, x, b)?;
            }
            Self::compare_scaled(cover, &s2, &v2, a, b)?;
            return Ok(Some(()));
        }
        Ok(None)
    }

    fn compare_scaled(
        cover: &mut Cover,
        s1: &Q,
        v1: &Self,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<()> {
        v1.domain_cuts(cover, b)?;
        if let Some(c) = plain_const_value(rhs, b)? {
            alg_domain_cuts(cover, rhs, b)?;
            return compare_against_const(cover, v1, &c.div(s1, b)?, b);
        }
        if let Some((s2, v2, dom2)) = extract_scaled_varexp(rhs, b)? {
            v2.domain_cuts(cover, b)?;
            for x in &dom2 {
                alg_domain_cuts(cover, x, b)?;
            }
            let k = s2.div(s1, b)?;
            if !k.sign().is_gt() {
                return Ok(());
            }
            if k.is_one() && is_same_item(cover, &v1.base, &v2.base, b)? {
                cover.compare(&v1.base, &const_alg(Q::one()), b)?;
                return cover.compare(&v1.exp, &v2.exp, b);
            }
            if k.is_one() && is_same_item(cover, &v1.exp, &v2.exp, b)? {
                cover.compare(&v1.exp, &const_alg(Q::zero()), b)?;
                return cover.compare(&v1.base, &v2.base, b);
            }
            return compare_via_log(cover, v1, &k, Some((&v2.base, &v2.exp)), b);
        }
        if let Some((c, e_mon, dom2)) = extract_scaled_exp(rhs, b)? {
            e_mon.domain_cuts(cover, b)?;
            for x in &dom2 {
                alg_domain_cuts(cover, x, b)?;
            }
            let k = c.div(s1, b)?;
            if !k.sign().is_gt() {
                return Ok(());
            }
            if e_mon.scale_base.is_one() {
                return compare_against_const(cover, v1, &k, b);
            }
            let rb = const_alg(e_mon.scale_base);
            return compare_via_log(cover, v1, &k, Some((&rb, &e_mon.scale_exp)), b);
        }
        if is_algebraic(rhs) {
            alg_domain_cuts(cover, rhs, b)?;
            let inv = Q::one().div(s1, b)?;
            let rhs_norm = alg_scale(cover, rhs, &inv, b)?;
            cover.compare(&rhs_norm, &const_alg(Q::zero()), b)?;
            if let Some((p, q)) =
                super::super::logarithm::match_varexp_power_pair(cover, &v1.base, &rhs_norm, b)?
            {
                cover.compare(&v1.base, &const_alg(Q::one()), b)?;
                return cover.compare(&v1.exp, &const_alg(Q::ratio(p, i64::from(q))?), b);
            }
            let one = const_alg(Q::one());
            return compare_via_log(cover, v1, &Q::one(), Some((&rhs_norm, &one)), b);
        }
        Err(Error::Unsupported("variable-base exponential comparison"))
    }
}
