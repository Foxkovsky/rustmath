//! Boundaries of real logarithmic products, same-base logarithmic rational
//! functions, linear combinations with commensurate bases, and nested towers.
use super::{Cover, Error, Form, Fraction, Item, Q, Result};
use math_kernel::{Budget, op};

mod align;
mod nested;
mod product;
mod rational;

use nested::NestedLog;
use product::LogProduct;
use rational::LogRational;

pub(super) const LEVEL: Error =
    Error::Unsupported("logarithmic comparison needs a rational level or matching factors");

#[derive(Debug)]
pub(super) struct Log(LogKind);

#[derive(Debug)]
enum LogKind {
    Product(LogProduct),
    Rational(LogRational),
    Nested(NestedLog),
}

impl Item {
    pub(super) fn number(n: i64) -> Self {
        Self::Value(Form::PLAIN, Fraction::constant(Q::from(n)))
    }

    pub(super) fn scalar_copy(&self, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Value(f, x) => Ok(Self::Value(*f, x.duplicate(b)?)),
            Self::SameBase(x) => Ok(Self::SameBase(Box::new(x.duplicate(b)?))),
            Self::Quadratic(x) => Ok(Self::Quadratic(Box::new(x.duplicate(b)?))),
            _ => Err(Error::Unsupported("logarithms require algebraic operands")),
        }
    }

    pub(super) fn plain_const(&self, b: &mut Budget) -> Result<Option<Q>> {
        match self {
            Self::Value(Form::PLAIN, f) => f.as_scalar(b),
            _ => Ok(None),
        }
    }

    pub(super) fn log_factor(&self, other: &Self, b: &mut Budget) -> Result<Option<Q>> {
        match (self, other) {
            (Self::Value(k, x), Self::Value(l, y)) if k == l && x == y => Ok(Some(Q::one())),
            (Self::SameBase(x), Self::SameBase(y)) if x == y => Ok(Some(Q::one())),
            (Self::Quadratic(x), Self::Quadratic(y)) if x == y => Ok(Some(Q::one())),
            (Self::Value(Form::PLAIN, x), Self::Value(Form::PLAIN, y)) => {
                match (x.as_scalar(b)?, y.as_scalar(b)?) {
                    (Some(a), Some(d)) => ratio(a, d, b),
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }
}

/// Euclid on logarithms, using division in Q. If two rationals above
/// one are powers of the same reduced rational h > 1, each subtraction
/// removes at least one bit from the numerator. The final row gives the
/// two relatively prime exponents. This needs no factorization.
pub(super) fn ratio(mut x: Q, mut y: Q, b: &mut Budget) -> Result<Option<Q>> {
    if !x.sign().is_gt() || !y.sign().is_gt() || x.is_one() || y.is_one() {
        return Ok(None);
    }
    let one = Q::one();
    let reverse = (x < one) != (y < one);
    if x < one {
        x = one.div(&x, b)?;
    }
    if y < one {
        y = one.div(&y, b)?;
    }
    let limit = x.bits().max(y.bits()) as u64;
    let (mut l, mut r) = ((1u64, 0u64), (0u64, 1u64));
    while x != y {
        if l.0 + r.0 > limit || l.1 + r.1 > limit {
            return Ok(None);
        }
        let (large, small, row, other) = if x > y {
            (&mut x, &y, &mut l, r)
        } else {
            (&mut y, &x, &mut r, l)
        };
        let next = large.div(small, b)?;
        if next.bits() >= large.bits() {
            return Ok(None);
        }
        *large = next;
        row.0 += other.0;
        row.1 += other.1;
    }
    let n = i64::try_from(l.1 + r.1).map_err(|_| LEVEL)?;
    let d = i64::try_from(l.0 + r.0).map_err(|_| LEVEL)?;
    Ok(Some(Q::ratio(if reverse { -n } else { n }, d)?))
}

impl Log {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        match &self.0 {
            LogKind::Product(p) => Ok(Self(LogKind::Product(p.duplicate(b)?))),
            LogKind::Rational(r) => Ok(Self(LogKind::Rational(r.duplicate(b)?))),
            LogKind::Nested(n) => Ok(Self(LogKind::Nested(n.duplicate(b)?))),
        }
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        match &self.0 {
            LogKind::Product(p) => p.domain_cuts(cover, b),
            LogKind::Rational(r) => r.domain_cuts(cover, b),
            LogKind::Nested(n) => n.domain_cuts(cover, b),
        }
    }

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<()> {
        match &self.0 {
            LogKind::Product(p) => p.compare_with_rat(level, cover, b),
            LogKind::Rational(r) => {
                let rhs = r.constant_like(level.clone(), b)?;
                LogRational::compare_cuts(r, &rhs, cover, b)
            }
            LogKind::Nested(n) => n.compare_with_rat(level, cover, b),
        }
    }

    fn as_rational(&self, b: &mut Budget) -> Result<Option<LogRational>> {
        match &self.0 {
            LogKind::Rational(r) => Ok(Some(r.duplicate(b)?)),
            LogKind::Product(p) => p.to_rational(b),
            LogKind::Nested(_) => Ok(None),
        }
    }

    fn as_linear_term(&self, b: &mut Budget) -> Result<Option<product::LinearTerm>> {
        match &self.0 {
            LogKind::Product(p) => p.as_linear_term(b),
            LogKind::Rational(r) => r.as_linear_term(b),
            LogKind::Nested(_) => Ok(None),
        }
    }

    fn depth(&self) -> u8 {
        match &self.0 {
            LogKind::Nested(n) => n.depth,
            _ => 1,
        }
    }
}

fn item_to_rational(
    x: &Item,
    template: &LogRational,
    b: &mut Budget,
) -> Result<Option<LogRational>> {
    if let Some(c) = x.plain_const(b)? {
        return Ok(Some(template.constant_like(c, b)?));
    }
    let Item::Log(log) = x else {
        return Ok(None);
    };
    match &log.0 {
        LogKind::Rational(r) => template.align_rational(r, b),
        LogKind::Product(p) => template.align_product(p, b),
        LogKind::Nested(_) => Ok(None),
    }
}

fn try_rational_binary(
    name: &str,
    a: &Item,
    d: &Item,
    b: &mut Budget,
) -> Result<Option<LogRational>> {
    let template = match (a, d) {
        (Item::Log(l), _) => l.as_rational(b)?,
        (_, Item::Log(r)) => r.as_rational(b)?,
        _ => None,
    };
    let Some(tpl) = template else {
        return Ok(None);
    };
    let (Some(l), Some(r)) = (item_to_rational(a, &tpl, b)?, item_to_rational(d, &tpl, b)?) else {
        return Ok(None);
    };
    LogRational::binary(name, &l, &r, b).map(Some)
}

impl Cover {
    pub(super) fn logarithm(
        &mut self,
        argument: &Item,
        base: Option<&Item>,
        b: &mut Budget,
    ) -> Result<Item> {
        if let Item::Log(inner) = argument {
            return NestedLog::wrap(inner, base, self, b)
                .map(|n| Item::Log(Box::new(Log(LogKind::Nested(n)))));
        }
        LogProduct::atom(argument, base, self, b)
            .map(|p| Item::Log(Box::new(Log(LogKind::Product(p)))))
    }

    pub(super) fn log_unary(&mut self, name: &str, a: &Item, b: &mut Budget) -> Result<Item> {
        let Item::Log(log) = a else {
            return Err(LEVEL);
        };
        match (name, &log.0) {
            (op::NEG, LogKind::Product(p)) => {
                let mut out = p.duplicate(b)?;
                out.scale = out.scale.neg();
                Ok(Item::Log(Box::new(Log(LogKind::Product(out)))))
            }
            (op::NEG, LogKind::Rational(r)) => Ok(Item::Log(Box::new(Log(LogKind::Rational(
                r.duplicate(b)?.negate(b)?,
            ))))),
            (op::NEG, LogKind::Nested(n)) => {
                let mut out = n.duplicate(b)?;
                out.scale = out.scale.neg();
                Ok(Item::Log(Box::new(Log(LogKind::Nested(out)))))
            }
            (op::ABS, LogKind::Rational(r)) => Ok(Item::Log(Box::new(Log(LogKind::Rational(
                r.duplicate(b)?.apply_abs(),
            ))))),
            (op::ABS, LogKind::Product(p)) => {
                if let Some(r) = p.to_rational(b)? {
                    return Ok(Item::Log(Box::new(Log(LogKind::Rational(r.apply_abs())))));
                }
                Err(LEVEL)
            }
            (op::ABS, LogKind::Nested(n)) => {
                let mut out = n.duplicate(b)?;
                out.abs = true;
                Ok(Item::Log(Box::new(Log(LogKind::Nested(out)))))
            }
            _ => Err(LEVEL),
        }
    }

    pub(super) fn log_power(&mut self, a: &Item, exponent: &Item, b: &mut Budget) -> Result<Item> {
        let Item::Log(log) = a else {
            return Err(LEVEL);
        };
        let n = exponent
            .plain()?
            .as_scalar(b)?
            .and_then(|q| q.integer())
            .ok_or(Error::Unsupported(
                "logarithm powers require an integer exponent",
            ))?;
        let Some(r) = log.as_rational(b)? else {
            return Err(LEVEL);
        };
        let out = r.pow_int(n, b)?;
        Ok(Item::Log(Box::new(Log(LogKind::Rational(out)))))
    }

    pub(super) fn log_binary(
        &mut self,
        name: &str,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if matches!(name, op::MUL | op::DIV) {
            if let Some(out) = NestedLog::try_scale(name, a, d, b)? {
                return Ok(Item::Log(Box::new(Log(LogKind::Nested(out)))));
            }
            if !matches!(a, Item::Log(l) if matches!(l.0, LogKind::Rational(_)))
                && !matches!(d, Item::Log(r) if matches!(r.0, LogKind::Rational(_)))
                && let Some(out) = LogProduct::try_binary(name, a, d, self, b)?
            {
                return Ok(Item::Log(Box::new(Log(LogKind::Product(out)))));
            }
            if let Some(r) = try_rational_binary(name, a, d, b)? {
                return Ok(Item::Log(Box::new(Log(LogKind::Rational(r)))));
            }
            return Err(LEVEL);
        }
        if matches!(name, op::ADD | op::SUB) {
            if let Some(r) = try_rational_binary(name, a, d, b)? {
                return Ok(Item::Log(Box::new(Log(LogKind::Rational(r)))));
            }
            if let Some(out) = product::try_combine_sum(name, a, d, self, b)? {
                return Ok(Item::Log(Box::new(Log(LogKind::Product(out)))));
            }
        }
        Err(LEVEL)
    }

    pub(super) fn log_order(&mut self, left: &Item, right: &Item, b: &mut Budget) -> Result<()> {
        if let Item::Log(l) = left {
            l.domain_cuts(self, b)?;
        }
        if let Item::Log(r) = right {
            r.domain_cuts(self, b)?;
        }
        if matches!(left, Item::Log(l) if matches!(l.0, LogKind::Nested(_)))
            || matches!(right, Item::Log(r) if matches!(r.0, LogKind::Nested(_)))
        {
            return NestedLog::compare_cuts(left, right, self, b);
        }
        if matches!(left, Item::Log(l) if matches!(l.0, LogKind::Rational(_)))
            || matches!(right, Item::Log(r) if matches!(r.0, LogKind::Rational(_)))
        {
            return compare_rational_items(left, right, self, b);
        }
        if LogProduct::compare_cuts(left, right, self, b).is_ok() {
            return Ok(());
        }
        compare_rational_items(left, right, self, b)
    }
}

fn compare_rational_items(
    left: &Item,
    right: &Item,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<()> {
    let tpl = match (left, right) {
        (Item::Log(l), _) => l.as_rational(b)?,
        (_, Item::Log(r)) => r.as_rational(b)?,
        _ => None,
    };
    if let Some(tpl) = tpl
        && let (Some(l), Some(r)) = (
            item_to_rational(left, &tpl, b)?,
            item_to_rational(right, &tpl, b)?,
        )
    {
        return LogRational::compare_cuts(&l, &r, cover, b);
    }
    if let Some(combined) = product::try_combine_sum(op::SUB, left, right, cover, b)? {
        return combined.compare_with_rat(&Q::zero(), cover, b);
    }
    Err(LEVEL)
}
