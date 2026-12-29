//! Legacy multiplicative `LogProd` fallback in `math-algebra` for unaligned
//! logarithmic products and quotients (e.g. `log_2(x) = log_3(x)`).
use super::super::exp::alg::{const_alg, copy_alg, is_algebraic, plain_const_value, strict_const};
use super::super::{Budget, Cover, Form, Fraction, Item, Q, Result};
use super::{LEVEL, Log, LogBase, LogRat};
use math_kernel::op;

#[derive(Debug)]
pub(in crate::lower) struct LogProd {
    pub(super) scale: Q,
    top: Vec<Item>,
    bottom: Vec<Item>,
}

fn number(n: i64) -> Item {
    Item::Value(Form::PLAIN, Fraction::constant(Q::from(n)))
}

fn factor(a: &Item, d: &Item, b: &mut Budget) -> Result<Option<Q>> {
    match (a, d) {
        (Item::Value(k, x), Item::Value(l, y)) if k == l && x == y => Ok(Some(Q::one())),
        (Item::SameBase(x), Item::SameBase(y)) if x == y => Ok(Some(Q::one())),
        (Item::Quadratic(x), Item::Quadratic(y)) if x == y => Ok(Some(Q::one())),
        (Item::Value(Form::PLAIN, x), Item::Value(Form::PLAIN, y)) => {
            match (x.as_scalar(b)?, y.as_scalar(b)?) {
                (Some(a), Some(d)) => ratio(a, d, b),
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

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

impl LogProd {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        let copy = |xs: &[Item], b: &mut Budget| {
            b.reserve(xs.len().saturating_mul(size_of::<Item>()))?;
            xs.iter()
                .map(|x| copy_alg(x, b))
                .collect::<Result<Vec<_>>>()
        };
        Ok(Self {
            scale: self.scale.mul(&Q::one(), b)?,
            top: copy(&self.top, b)?,
            bottom: copy(&self.bottom, b)?,
        })
    }

    fn from_rat(r: &LogRat, b: &mut Budget) -> Result<Option<Self>> {
        if r.invalid
            || !is_algebraic(&r.arg_num)
            || !is_algebraic(&r.arg_den)
            || matches!(&r.base, LogBase::Surd(_))
            || matches!(&r.base, LogBase::Alg(x) if !is_algebraic(x))
        {
            return Ok(None);
        }
        let one_den = matches!(&*r.arg_den, Item::Value(Form::PLAIN, f) if f.as_scalar(b)?.is_some_and(|q| q.is_one()));
        if !one_den {
            return Ok(None);
        }
        let base_item = match &r.base {
            LogBase::Natural | LogBase::Surd(_) => None,
            LogBase::Prim(q) => Some(Item::Value(Form::PLAIN, Fraction::constant(q.clone()))),
            LogBase::Alg(x) => Some(copy_alg(x, b)?),
        };
        if r.den.is_one()
            && r.guards.is_empty()
            && r.num.degree() == Some(1)
            && r.num.coefficient(0).is_zero()
        {
            return Ok(Some(Self {
                scale: r.num.coefficient(1),
                top: vec![copy_alg(&r.arg_num, b)?],
                bottom: base_item.into_iter().collect(),
            }));
        }
        if r.num.is_constant()
            && !r.num.is_zero()
            && r.den.degree() == Some(1)
            && r.den.coefficient(0).is_zero()
            && r.guards.len() <= 1
        {
            let scale = r.num.coefficient(0).div(&r.den.coefficient(1), b)?;
            return Ok(Some(Self {
                scale,
                top: base_item.into_iter().collect(),
                bottom: vec![copy_alg(&r.arg_num, b)?],
            }));
        }
        if r.num.is_zero() && r.den.is_one() && r.guards.is_empty() {
            return Ok(Some(Self {
                scale: Q::zero(),
                top: vec![],
                bottom: vec![],
            }));
        }
        Ok(None)
    }

    pub(super) fn read(x: &Item, b: &mut Budget) -> Result<Option<Self>> {
        b.reserve(size_of::<Self>())?;
        if let Item::Log(log) = x {
            return match log.as_ref() {
                Log::Prod(p) => p.duplicate(b).map(Some),
                Log::Rat(r) => Self::from_rat(r, b),
            };
        }
        let Some(c) = plain_const_value(x, b)? else {
            return Ok(None);
        };
        Ok(Some(Self {
            scale: c,
            top: vec![],
            bottom: vec![],
        }))
    }

    pub(super) fn combine(mut self, mut rhs: Self, divide: bool, b: &mut Budget) -> Result<Self> {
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
                if let Some(q) = factor(x, d, b)? {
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

    pub(super) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        for x in self.top.iter().chain(&self.bottom) {
            cover.compare(x, &number(0), b)?;
            cover.compare(x, &number(1), b)?;
        }
        Ok(())
    }

    pub(in crate::lower) fn try_as_log_rat_pair(
        &self,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Option<(Q, Item, Item)>> {
        if self.top.len() != 2 || self.bottom.len() > 2 {
            return Ok(None);
        }
        self.cuts(cover, b)?;
        let Ok(r0) = LogRat::read_item(cover, &self.top[0], self.bottom.first(), b) else {
            return Ok(None);
        };
        let Ok(r1) = LogRat::read_item(cover, &self.top[1], self.bottom.get(1), b) else {
            return Ok(None);
        };
        if matches!(&r0, Item::Log(l) if matches!(l.as_ref(), Log::Rat(_)))
            && matches!(&r1, Item::Log(l) if matches!(l.as_ref(), Log::Rat(_)))
        {
            Ok(Some((self.scale.mul(&Q::one(), b)?, r0, r1)))
        } else {
            Ok(None)
        }
    }

    pub(in crate::lower) fn try_as_log_rat_quotient(
        &self,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Option<(Item, LogRat)>> {
        let pair = match (self.top.as_slice(), self.bottom.as_slice()) {
            ([u], [v]) => Some(((u, None), (v, None))),
            ([u0, u1], [v0, v1]) => {
                let c = |x: &Item, b: &mut Budget| strict_const(x, b).map(|o| o.is_some());
                if c(v0, b)? && c(u1, b)? {
                    Some(((u0, Some(v0)), (v1, Some(u1))))
                } else if c(v1, b)? && c(u0, b)? {
                    Some(((u1, Some(v1)), (v0, Some(u0))))
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(((ua, ub), (va, vb))) = pair else {
            return Ok(None);
        };
        self.cuts(cover, b)?;
        let (Ok(num_v), Ok(den_v)) = (
            LogRat::read_item(cover, ua, ub, b),
            LogRat::read_item(cover, va, vb, b),
        ) else {
            return Ok(None);
        };
        let Item::Log(dl) = den_v else {
            return Ok(None);
        };
        let Log::Rat(den_lr) = *dl else {
            return Ok(None);
        };
        if !matches!(&num_v, Item::Log(l) if matches!(l.as_ref(), Log::Rat(_))) {
            return Ok(None);
        }
        let scaled = cover.log_binary(op::MUL, &const_alg(self.scale.clone()), &num_v, b)?;
        Ok(Some((scaled, den_lr)))
    }

    pub(super) fn order_against(self, cover: &mut Cover, rhs: Self, b: &mut Budget) -> Result<()> {
        self.cuts(cover, b)?;
        rhs.cuts(cover, b)?;
        if self.scale.is_zero() || rhs.scale.is_zero() {
            return Ok(());
        }
        let mut log = self.combine(rhs, true, b)?;
        log.reduce(b)?;
        let ([x], [d]) = (log.top.as_slice(), log.bottom.as_slice()) else {
            return Ok(());
        };
        let (p, q) = log.scale.exponent().ok_or(LEVEL)?;
        let a = cover.raise(x, &Q::from(p.abs()), b)?;
        let c = cover.raise(d, &Q::from(i64::from(q)), b)?;
        if p > 0 {
            return cover.compare(&a, &c, b);
        }
        let both = cover.call(op::MUL, &[&a, &c], b)?;
        cover.compare(&both, &number(1), b)
    }
}
