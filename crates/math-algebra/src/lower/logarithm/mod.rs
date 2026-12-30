//! Unified checked logarithms in `math-algebra`: `LogRat` with `LogProd` fallback.
use super::exp::alg::{
    alg_binary, alg_domain_cuts, alg_scale, const_alg, is_algebraic, is_exp_operand,
    plain_const_value,
};
use super::exp::poly::exact_log_int;
use super::{Budget, Cover, Error, Form, Item, Poly, Q, Result};
use math_kernel::op;

mod align_base;
mod combine;
mod laws;
pub(in crate::lower) mod poly;
mod prod;
mod quotient;
mod rat;
mod reduce_var;

pub(in crate::lower) use align_base::match_power_pair as match_varexp_power_pair;
use prod::LogProd;
pub(in crate::lower) use quotient::try_log_quotient_sum;
use rat::{ConstBaseKind, classify_const_base};
pub(in crate::lower) use rat::{LogBase, LogRat};
pub(in crate::lower) use reduce_var::{try_var_log_base_swap, try_var_log_collapse};

fn const_log_rat(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    if let Item::Log(log) = item
        && let Log::Rat(r) = log.as_ref()
        && r.num.is_constant()
        && r.den.is_constant()
        && !r.den.coefficient(0).is_zero()
    {
        return Ok(Some(r.num.coefficient(0).div(&r.den.coefficient(0), b)?));
    }
    Ok(None)
}

pub(super) fn try_const_base_power(
    cover: &mut Cover,
    base: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if !is_algebraic(base) {
        return Ok(None);
    }
    // b^(u L) = (b^L)^u. The recursive calls take a single logarithm
    // and an algebraic value, so neither re-enters the product case.
    if let Item::Factored(f) = exponent
        && f.exact
        && !f.invalid
        && f.den.is_empty()
        && f.guards.is_empty()
        && let [(a, false), (d, false)] = f.num.as_slice()
    {
        let (u, log) = if is_algebraic(a) { (a, d) } else { (d, a) };
        if !is_algebraic(u) || !matches!(log, Item::Log(_)) {
            return Ok(None);
        }
        f.domain_cuts(cover, b)?;
        let sign = Q::from(i64::from(f.sign));
        if let Some(c) = const_log_rat(log, b)? {
            let exponent = alg_scale(cover, u, &sign.mul(&c, b)?, b)?;
            return try_const_base_power(cover, base, &exponent, b);
        }
        let Some(inner) = try_const_base_power(cover, base, log, b)? else {
            return Ok(None);
        };
        let u = alg_scale(cover, u, &sign, b)?;
        return try_const_base_power(cover, &inner, &u, b);
    }
    match classify_const_base(base, b)? {
        ConstBaseKind::Invalid => Err(Error::Unsupported("non-positive exponential base")),
        ConstBaseKind::One => {
            if is_exp_operand(exponent) || matches!(exponent, Item::Log(_)) {
                let one = const_alg(Q::one());
                return Ok(Some(cover.require(&one, &[base, exponent], b)?));
            }
            Ok(None)
        }
        ConstBaseKind::PrimPower(r, p, q) => {
            if let Item::Log(lg) = exponent
                && let Log::Rat(lr) = lg.as_ref()
                && let Some(res) = lr.try_exp_collapse(cover, base, &r, p, q, b)?
            {
                return Ok(Some(res));
            }
            if !is_exp_operand(exponent) {
                return Ok(None);
            }
            alg_domain_cuts(cover, base, b)?;
            let scale = Q::ratio(p, i64::from(q))?;
            let scaled = alg_scale(cover, exponent, &scale, b)?;
            Ok(Some(super::exp::Exp::from_const_base(
                cover, &r, &scaled, b,
            )?))
        }
        ConstBaseKind::Other => Ok(None),
    }
}

#[derive(Debug)]
pub(in crate::lower) enum Log {
    Rat(LogRat),
    Prod(LogProd),
}

const LEVEL: Error =
    Error::Unsupported("logarithmic comparison needs a rational level or matching factors");

impl Log {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Rat(r) => Ok(Self::Rat(r.duplicate(b)?)),
            Self::Prod(p) => Ok(Self::Prod(p.duplicate(b)?)),
        }
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        match self {
            Self::Rat(r) => r.domain_cuts(cover, b),
            Self::Prod(p) => p.cuts(cover, b),
        }
    }

    pub(super) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        match self {
            Self::Rat(r) => r.cuts(cover, b),
            Self::Prod(p) => p.cuts(cover, b),
        }
    }

    pub(super) fn negate(self, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Rat(r) => Ok(Self::Rat(r.negate(b)?)),
            Self::Prod(mut p) => {
                p.scale = p.scale.neg();
                Ok(Self::Prod(p))
            }
        }
    }

    pub(super) fn int_power(&self, k: i64, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Rat(r) => Ok(Self::Rat(r.duplicate(b)?.int_power(k, b)?)),
            Self::Prod(_) => Err(Error::Unsupported(
                "logarithmic power requires rational log",
            )),
        }
    }
}

impl Cover {
    pub(super) fn logarithm(
        &mut self,
        argument: &Item,
        base: Option<&Item>,
        b: &mut Budget,
    ) -> Result<Item> {
        LogRat::read_item(self, argument, base, b)
    }

    pub(super) fn log_binary(
        &mut self,
        name: &str,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if let Some(r) = LogRat::combine_item(self, name, a, d, b)? {
            return Ok(Item::Log(Box::new(Log::Rat(r))));
        }
        if matches!(name, op::MUL | op::DIV) {
            if let (Some(la), Some(ld)) = (LogProd::read(a, b)?, LogProd::read(d, b)?) {
                if !matches!(a, Item::Log(_)) && is_algebraic(a) {
                    alg_domain_cuts(self, a, b)?;
                }
                if !matches!(d, Item::Log(_)) && is_algebraic(d) {
                    alg_domain_cuts(self, d, b)?;
                }
                return Ok(Item::Log(Box::new(Log::Prod(la.combine(
                    ld,
                    name == op::DIV,
                    b,
                )?))));
            }
            return Ok(Item::Factored(Box::new(super::exp::Factored::combine(
                name, a, d, b,
            )?)));
        }
        if matches!(name, op::ADD | op::SUB) {
            if let Some(v) = quotient::try_log_quotient_sum(self, name, a, d, b)? {
                return Ok(v);
            }
            return super::exp::LinCombo::combine(self, name, a, d, b);
        }
        Err(Error::Unsupported("incompatible logarithmic operands"))
    }

    pub(super) fn log_order(&mut self, left: &Item, right: &Item, b: &mut Budget) -> Result<()> {
        if let Item::Log(l) = left {
            l.domain_cuts(self, b)?;
        }
        if let Item::Log(r) = right {
            r.domain_cuts(self, b)?;
        }
        if let Some(diff) = LogRat::combine_item(self, op::SUB, left, right, b)? {
            return diff.cuts(self, b);
        }
        if let Some(c) = const_log_rat(left, b)? {
            return self.compare(&const_alg(c), right, b);
        }
        if let Some(c) = const_log_rat(right, b)? {
            return self.compare(left, &const_alg(c), b);
        }
        if let (Some(lhs), Some(rhs)) = (LogProd::read(left, b)?, LogProd::read(right, b)?) {
            let mut probe = Cover::default();
            if lhs
                .duplicate(b)?
                .order_against(&mut probe, rhs.duplicate(b)?, b)
                .is_ok()
            {
                if !matches!(left, Item::Log(_)) && plain_const_value(left, b)?.is_some() {
                    alg_domain_cuts(self, left, b)?;
                }
                if !matches!(right, Item::Log(_)) && plain_const_value(right, b)?.is_some() {
                    alg_domain_cuts(self, right, b)?;
                }
                return lhs.order_against(self, rhs, b);
            }
        }
        if let Some(diff) = quotient::try_log_quotient_sum(self, op::SUB, left, right, b)? {
            return match diff {
                Item::Factored(f) => f.cuts(self, b),
                _ => Ok(()),
            };
        }
        let _ = LEVEL;
        super::exp::LinCombo::compare(self, left, right, b)
    }
}

pub(super) fn try_collapse_exp_arg(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    rb: &Q,
    pb: i64,
    qb: u32,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Item::Exp(e) = arg else {
        return Ok(None);
    };
    if e.invalid || !e.is_monomial() {
        return Ok(None);
    }
    let c = e.num.coefficient(0).div(&e.den.coefficient(0), b)?;
    if !c.sign().is_gt() {
        return Ok(None);
    }
    let Some(m_c) = exact_log_int(&c, rb, b)? else {
        return Ok(None);
    };
    let scale = Q::ratio(i64::from(qb), pb)?;
    let raw = if e.scale_base.is_one() {
        const_alg(Q::from(m_c).mul(&scale, b)?)
    } else {
        let Some(m_s) = exact_log_int(&e.scale_base, rb, b)? else {
            return Ok(None);
        };
        let term = alg_scale(cover, &e.scale_exp, &Q::from(m_s), b)?;
        let shifted = if m_c == 0 {
            term
        } else {
            alg_binary(cover, op::ADD, &term, &const_alg(Q::from(m_c)), b)?
        };
        alg_scale(cover, &shifted, &scale, b)?
    };
    Ok(Some(cover.require(&raw, &[arg, base_item], b)?))
}

pub(super) fn try_collapse_same_base_arg(
    cover: &mut Cover,
    arg: &Item,
    rb: &Q,
    pb: i64,
    qb: u32,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Item::SameBase(sb) = arg else {
        return Ok(None);
    };
    if sb.index == 0
        || (sb.base.numerator().is_constant() && sb.base.denominator().is_constant())
        || sb.zero.as_ref().is_some_and(|z| z.sign().is_gt())
    {
        return Ok(None);
    }
    let Some(pos) = &sb.pos else {
        return Ok(None);
    };
    let Some((c, e)) = pos.guards.is_empty().then(|| pos.as_monomial()).flatten() else {
        return Ok(None);
    };
    if !c.sign().is_gt() || e == 0 {
        return Ok(None);
    }
    let two_sided = match &sb.neg {
        None => false,
        Some(neg) if !neg.guards.is_empty() => return Ok(None),
        Some(neg) => match neg.as_monomial() {
            Some((cn, _)) if cn.sign().is_lt() => false,
            Some((cn, en)) if cn == c && en == e => true,
            _ => return Ok(None),
        },
    };
    let Some(m_c) = exact_log_int(&c, rb, b)? else {
        return Ok(None);
    };
    sb.domain_cuts(cover, b)?;
    let scale = Q::ratio(i64::from(qb), pb)?;
    let base_item = Item::Value(Form::PLAIN, sb.base.duplicate(b)?);
    let (h_item, eff_den) = if two_sided {
        (
            alg_binary(cover, op::MUL, &base_item, &base_item, b)?,
            i64::from(sb.index)
                .checked_mul(2)
                .ok_or(Error::Unsupported("same-base log index overflow"))?,
        )
    } else {
        (base_item, i64::from(sb.index))
    };
    let slope = Q::ratio(i64::from(e), eff_den)?.mul(&scale, b)?;
    let c0 = Q::from(m_c).mul(&scale, b)?;
    Ok(Some(LogRat::atom(
        LogBase::Prim(rb.clone()),
        h_item,
        Poly::from_coefficients(vec![c0, slope]),
        Poly::one(),
        Vec::new(),
    )))
}
