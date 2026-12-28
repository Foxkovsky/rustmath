//! Boundaries of products and quotients of logarithms. A factor ln u
//! changes sign at u = 1 and requires u > 0 even after cancellation.

use super::{Cover, Error, Form, Fraction, Item, Q, Result};
use math_kernel::{Budget, op};

#[derive(Debug)]
pub(super) struct Log {
    scale: Q,
    top: Vec<Item>,
    bottom: Vec<Item>,
}

const LEVEL: Error =
    Error::Unsupported("logarithmic comparison needs a rational level or matching factors");

impl Item {
    fn number(n: i64) -> Self {
        Self::Value(Form::PLAIN, Fraction::constant(Q::from(n)))
    }

    fn scalar_copy(&self, b: &mut Budget) -> Result<Self> {
        match self {
            Self::Value(f, x) => Ok(Self::Value(*f, x.duplicate(b)?)),
            Self::SameBase(x) => Ok(Self::SameBase(Box::new(x.duplicate(b)?))),
            Self::Quadratic(x) => Ok(Self::Quadratic(Box::new(x.duplicate(b)?))),
            _ => Err(Error::Unsupported("logarithms require algebraic operands")),
        }
    }

    fn factor(&self, other: &Self, b: &mut Budget) -> Result<Option<Q>> {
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
fn ratio(mut x: Q, mut y: Q, b: &mut Budget) -> Result<Option<Q>> {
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
    fn read(x: &Item, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        if let Item::Log(log) = x {
            let copy = |xs: &[Item], b: &mut Budget| {
                b.reserve(xs.len().saturating_mul(size_of::<Item>()))?;
                xs.iter()
                    .map(|x| x.scalar_copy(b))
                    .collect::<Result<Vec<_>>>()
            };
            return Ok(Self {
                scale: log.scale.mul(&Q::one(), b)?,
                top: copy(&log.top, b)?,
                bottom: copy(&log.bottom, b)?,
            });
        }
        let c = x.plain()?.as_scalar(b)?.ok_or(LEVEL)?;
        Ok(Self {
            scale: c,
            top: vec![],
            bottom: vec![],
        })
    }

    fn combine(mut self, mut rhs: Self, divide: bool, b: &mut Budget) -> Result<Self> {
        self.scale = if divide {
            std::mem::swap(&mut rhs.top, &mut rhs.bottom);
            self.scale.div(&rhs.scale, b)?
        } else {
            self.scale.mul(&rhs.scale, b)?
        };
        b.reserve((rhs.top.len() + rhs.bottom.len()).saturating_mul(size_of::<Item>()))?;
        self.top.extend(rhs.top);
        self.bottom.extend(rhs.bottom);
        Ok(self)
    }

    fn reduce(&mut self, b: &mut Budget) -> Result<()> {
        if self.top.len() != self.bottom.len() {
            return Err(LEVEL);
        }
        let mut i = 0;
        while self.top.len() > 1 {
            let x = self.top.get(i).ok_or(LEVEL)?;
            let mut j = 0;
            while let Some(d) = self.bottom.get(j) {
                b.work(1)?;
                if let Some(q) = x.factor(d, b)? {
                    self.scale = self.scale.mul(&q, b)?;
                    break;
                }
                j += 1;
            }
            if j < self.bottom.len() {
                self.top.remove(i);
                self.bottom.remove(j);
            } else {
                i += 1;
            }
        }
        Ok(())
    }
}

impl Cover {
    pub(super) fn logarithm(
        &mut self,
        argument: &Item,
        base: Option<&Item>,
        b: &mut Budget,
    ) -> Result<Item> {
        b.reserve(size_of::<Log>() + 2 * size_of::<Item>())?;
        let argument = argument.scalar_copy(b)?;
        let base = base.map(|x| x.scalar_copy(b)).transpose()?;
        self.needs_sign_domain = true;
        for x in std::iter::once(&argument).chain(&base) {
            self.compare(x, &Item::number(0), b)?;
            self.compare(x, &Item::number(1), b)?;
        }
        Ok(Item::Log(Box::new(Log {
            scale: Q::one(),
            top: vec![argument],
            bottom: base.into_iter().collect(),
        })))
    }

    pub(super) fn log_product(
        name: &str,
        a: &Item,
        d: Option<&Item>,
        b: &mut Budget,
    ) -> Result<Item> {
        let mut v = Log::read(a, b)?;
        if let Some(d) = d {
            v = v.combine(Log::read(d, b)?, name == op::DIV, b)?;
        } else {
            v.scale = v.scale.neg();
        }
        Ok(Item::Log(Box::new(v)))
    }

    pub(super) fn log_order(&mut self, left: &Item, right: &Item, b: &mut Budget) -> Result<()> {
        let lhs = Log::read(left, b)?;
        let rhs = Log::read(right, b)?;
        if lhs.scale.is_zero() || rhs.scale.is_zero() {
            return Ok(());
        }
        let mut log = lhs.combine(rhs, true, b)?;
        log.reduce(b)?;
        let ([x], [d]) = (log.top.as_slice(), log.bottom.as_slice()) else {
            return Ok(());
        };
        let (p, q) = log.scale.exponent().ok_or(LEVEL)?;
        let a = self.raise(x, &Q::from(p.abs()), b)?;
        let c = self.raise(d, &Q::from(i64::from(q)), b)?;
        if p > 0 {
            return self.compare(&a, &c, b);
        }
        let both = self.call(op::MUL, &[&a, &c], b)?;
        self.compare(&both, &Item::number(1), b)
    }
}
