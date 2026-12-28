//! Logarithmic products `alg(x) * scale * prod ln(u_i) / prod ln(v_j)` and
//! linear combination folding for commensurate bases.
use super::super::{Cover, Form, Item, Q, Result};
use super::align::MAX_DEGREE;
use super::rational::LogRational;
use super::{LEVEL, LogKind};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::{Budget, op};

const MAX_COMBINE_EXP: u32 = 16;

#[derive(Debug)]
pub(super) struct LogProduct {
    pub(super) scale: Q,
    pub(super) alg: Option<Item>,
    pub(super) top: Vec<Item>,
    pub(super) bottom: Vec<Item>,
}

pub(super) struct LinearTerm {
    pub(super) scale: Q,
    pub(super) base: Option<Item>,
    pub(super) arg: Item,
    pub(super) shift: Q,
}

fn copy_items(xs: &[Item], b: &mut Budget) -> Result<Vec<Item>> {
    b.reserve(xs.len().saturating_mul(size_of::<Item>()))?;
    xs.iter().map(|x| x.scalar_copy(b)).collect()
}

fn same_alg(a: &Item, d: &Item) -> bool {
    match (a, d) {
        (Item::Value(k1, f1), Item::Value(k2, f2)) => k1 == k2 && f1 == f2,
        (Item::SameBase(x), Item::SameBase(y)) => x == y,
        (Item::Quadratic(x), Item::Quadratic(y)) => x == y,
        _ => false,
    }
}

fn proportional_alg(a: Option<&Item>, d: Option<&Item>, b: &mut Budget) -> Result<Option<Q>> {
    match (a, d) {
        (None, None) => Ok(Some(Q::one())),
        (Some(x), Some(y)) => {
            if same_alg(x, y) {
                return Ok(Some(Q::one()));
            }
            let (Item::Value(Form::PLAIN, fx), Item::Value(Form::PLAIN, fy)) = (x, y) else {
                return Ok(None);
            };
            let lhs = fx.numerator().mul(fy.denominator(), b)?;
            let rhs = fy.numerator().mul(fx.denominator(), b)?;
            if lhs.is_zero() || rhs.is_zero() || lhs.degree() != rhs.degree() {
                return Ok(None);
            }
            let (Some(la), Some(ld)) = (lhs.leading(), rhs.leading()) else {
                return Ok(None);
            };
            let k = la.div(ld, b)?;
            Ok((lhs == rhs.scale(&k, b)?).then_some(k))
        }
        _ => Ok(None),
    }
}

impl LogProduct {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            scale: self.scale.mul(&Q::one(), b)?,
            alg: self.alg.as_ref().map(|x| x.scalar_copy(b)).transpose()?,
            top: copy_items(&self.top, b)?,
            bottom: copy_items(&self.bottom, b)?,
        })
    }

    pub(super) fn atom(
        argument: &Item,
        base: Option<&Item>,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Self> {
        b.reserve(size_of::<Self>() + 2 * size_of::<Item>())?;
        let argument = argument.scalar_copy(b)?;
        let base = base.map(|x| x.scalar_copy(b)).transpose()?;
        cover.needs_sign_domain = true;
        for x in std::iter::once(&argument).chain(&base) {
            cover.compare(x, &Item::number(0), b)?;
            cover.compare(x, &Item::number(1), b)?;
        }
        Ok(Self {
            scale: Q::one(),
            alg: None,
            top: vec![argument],
            bottom: base.into_iter().collect(),
        })
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        if let Some(a) = &self.alg {
            cover.compare(a, &Item::number(0), b)?;
        }
        for x in self.top.iter().chain(&self.bottom) {
            cover.compare(x, &Item::number(0), b)?;
            cover.compare(x, &Item::number(1), b)?;
        }
        Ok(())
    }

    fn from_item(x: &Item, b: &mut Budget) -> Result<Option<Self>> {
        if let Item::Log(log) = x {
            return match &log.0 {
                LogKind::Product(p) => p.duplicate(b).map(Some),
                _ => Ok(None),
            };
        }
        if let Some(c) = x.plain_const(b)? {
            return Ok(Some(Self {
                scale: c,
                alg: None,
                top: vec![],
                bottom: vec![],
            }));
        }
        let Ok(alg) = x.scalar_copy(b) else {
            return Ok(None);
        };
        Ok(Some(Self {
            scale: Q::one(),
            alg: Some(alg),
            top: vec![],
            bottom: vec![],
        }))
    }

    pub(super) fn try_binary(
        name: &str,
        a: &Item,
        d: &Item,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let (Some(mut lhs), Some(mut rhs)) = (Self::from_item(a, b)?, Self::from_item(d, b)?)
        else {
            return Ok(None);
        };
        let divide = name == op::DIV;
        if divide && rhs.scale.is_zero() {
            return Err(LEVEL);
        }
        lhs.alg = match (lhs.alg.take(), rhs.alg.take()) {
            (None, None) => None,
            (Some(x), None) => Some(x),
            (None, Some(y)) if !divide => Some(y),
            (None, Some(y)) => Some(cover.call(op::DIV, &[&Item::number(1), &y], b)?),
            (Some(x), Some(y)) => Some(cover.call(name, &[&x, &y], b)?),
        };
        if let Some(a) = &lhs.alg {
            cover.compare(a, &Item::number(0), b)?;
        }
        lhs.scale = if divide {
            std::mem::swap(&mut rhs.top, &mut rhs.bottom);
            lhs.scale.div(&rhs.scale, b)?
        } else {
            lhs.scale.mul(&rhs.scale, b)?
        };
        b.reserve((rhs.top.len() + rhs.bottom.len()).saturating_mul(size_of::<Item>()))?;
        lhs.top.extend(rhs.top);
        lhs.bottom.extend(rhs.bottom);
        Ok(Some(lhs))
    }

    pub(super) fn as_linear_term(&self, b: &mut Budget) -> Result<Option<LinearTerm>> {
        if self.alg.is_some() || self.top.len() != 1 || self.bottom.len() > 1 {
            return Ok(None);
        }
        Ok(Some(LinearTerm {
            scale: self.scale.mul(&Q::one(), b)?,
            base: self.bottom.first().map(|x| x.scalar_copy(b)).transpose()?,
            arg: self.top[0].scalar_copy(b)?,
            shift: Q::zero(),
        }))
    }

    /// Convert a pure logarithmic product without variable algebraic factor to a
    /// `LogRational` template when every factor shares one base/argument atom.
    pub(super) fn to_rational(&self, b: &mut Budget) -> Result<Option<LogRational>> {
        if self.alg.is_some() || self.top.is_empty() || self.bottom.len() > self.top.len() {
            return Ok(None);
        }
        if self.top.len() > MAX_DEGREE || self.bottom.len() > MAX_DEGREE {
            return Ok(None);
        }
        let base = if self.bottom.is_empty() {
            None
        } else if self.bottom.len() == self.top.len() {
            Some(self.bottom[0].scalar_copy(b)?)
        } else {
            return Ok(None);
        };
        let tpl = LogRational::atom(base, self.top[0].scalar_copy(b)?, b)?;
        tpl.align_product(self, b)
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
                if let Some(q) = x.log_factor(d, b)? {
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

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if level.is_zero() || self.scale.is_zero() {
            return Ok(());
        }
        if self.alg.is_some() {
            return Err(LEVEL);
        }
        let rhs = Self {
            scale: level.clone(),
            alg: None,
            top: vec![],
            bottom: vec![],
        };
        compare_products(self, &rhs, cover, b)
    }

    pub(super) fn compare_cuts(
        left: &Item,
        right: &Item,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<()> {
        let (Some(lhs), Some(rhs)) = (Self::from_item(left, b)?, Self::from_item(right, b)?) else {
            return Err(LEVEL);
        };
        compare_products(&lhs, &rhs, cover, b)
    }
}

fn compare_products(
    lhs: &LogProduct,
    rhs: &LogProduct,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<()> {
    lhs.domain_cuts(cover, b)?;
    rhs.domain_cuts(cover, b)?;
    if lhs.scale.is_zero() || rhs.scale.is_zero() {
        return Ok(());
    }
    let Some(alg_ratio) = proportional_alg(lhs.alg.as_ref(), rhs.alg.as_ref(), b)? else {
        return Err(LEVEL);
    };
    let mut combined = lhs.duplicate(b)?;
    let mut other = rhs.duplicate(b)?;
    std::mem::swap(&mut other.top, &mut other.bottom);
    combined.scale = combined.scale.mul(&alg_ratio, b)?.div(&other.scale, b)?;
    combined.top.extend(other.top);
    combined.bottom.extend(other.bottom);
    combined.reduce(b)?;
    let ([x], [d]) = (combined.top.as_slice(), combined.bottom.as_slice()) else {
        return Ok(());
    };
    emit_log_level_cut(x, d, &combined.scale, cover, b)
}

/// Emit algebraic cuts for `log_d(x) = 1 / scale` (`scale * ln(x) / ln(d) = 1`).
pub(super) fn emit_log_level_cut(
    x: &Item,
    d: &Item,
    scale: &Q,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<()> {
    let (p, q) = scale.exponent().ok_or(LEVEL)?;
    let a = cover.raise(x, &Q::from(p.abs()), b)?;
    let c = cover.raise(d, &Q::from(i64::from(q)), b)?;
    if p > 0 {
        return cover.compare(&a, &c, b);
    }
    let both = cover.call(op::MUL, &[&a, &c], b)?;
    cover.compare(&both, &Item::number(1), b)
}

fn as_linear_or_const(x: &Item, b: &mut Budget) -> Result<Option<(Option<LinearTerm>, Q)>> {
    if let Some(c) = x.plain_const(b)? {
        return Ok(Some((None, c)));
    }
    let Item::Log(log) = x else {
        return Ok(None);
    };
    let Some(term) = log.as_linear_term(b)? else {
        return Ok(None);
    };
    let shift = term.shift.clone();
    Ok(Some((Some(term), shift)))
}

fn signed_pow(base: &Item, exp: i64, cover: &mut Cover, b: &mut Budget) -> Result<Item> {
    if exp == 0 {
        return Ok(Item::number(1));
    }
    let mag = u32::try_from(exp.unsigned_abs()).map_err(|_| LEVEL)?;
    if mag > MAX_COMBINE_EXP {
        return Err(LEVEL);
    }
    let p = cover.raise(base, &Q::from(i64::from(mag)), b)?;
    if exp > 0 {
        Ok(p)
    } else {
        cover.call(op::DIV, &[&Item::number(1), &p], b)
    }
}

/// Fold `r_1 log_{B_1}(A_1) ± r_2 log_{B_2}(A_2) + c` into a single `LogProduct`
/// when `B_1, B_2` are commensurate (or both `None` with `c = 0`).
pub(super) fn try_combine_sum(
    name: &str,
    a: &Item,
    d: &Item,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<Option<LogProduct>> {
    let (Some((t1, s1)), Some((t2, s2))) = (as_linear_or_const(a, b)?, as_linear_or_const(d, b)?)
    else {
        return Ok(None);
    };
    let sub = name == op::SUB;
    let c = if sub {
        s1.sub(&s2, b)?
    } else {
        s1.add(&s2, b)?
    };
    let (t1, t2) = match (t1, t2) {
        (Some(x), Some(mut y)) => {
            if sub {
                y.scale = y.scale.neg();
            }
            (x, Some(y))
        }
        (Some(x), None) => (x, None),
        (None, Some(mut y)) => {
            if sub {
                y.scale = y.scale.neg();
            }
            (y, None)
        }
        (None, None) => return Ok(None),
    };
    fold_linear_terms(&t1, t2.as_ref(), &c, cover, b)
}

fn common_integer_exponents(
    r1: &Q,
    r2: &Q,
    c: &Q,
    b: &mut Budget,
) -> Result<Option<(u32, i64, i64, i64)>> {
    let denom = |q: &Q| -> Result<u32> {
        Ok(if q.is_zero() {
            1
        } else {
            q.exponent().ok_or(LEVEL)?.1
        })
    };
    let (d1, d2, dc) = (denom(r1)?, denom(r2)?, denom(c)?);
    let l12 = (d1 / d1.gcd(d2)).checked_mul(d2).ok_or(LEVEL)?;
    let lcm = (l12 / l12.gcd(dc)).checked_mul(dc).ok_or(LEVEL)?;
    if lcm > MAX_COMBINE_EXP {
        return Ok(None);
    }
    let df = Q::from(i64::from(lcm));
    let n1 = r1.mul(&df, b)?.integer().ok_or(LEVEL)?;
    let n2 = r2.mul(&df, b)?.integer().ok_or(LEVEL)?;
    let nc = c.mul(&df, b)?.integer().ok_or(LEVEL)?;
    if n1
        .unsigned_abs()
        .max(n2.unsigned_abs())
        .max(nc.unsigned_abs())
        > u64::from(MAX_COMBINE_EXP)
    {
        return Ok(None);
    }
    Ok(Some((lcm, n1, n2, nc)))
}

fn fold_linear_terms(
    t1: &LinearTerm,
    t2: Option<&LinearTerm>,
    c: &Q,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<Option<LogProduct>> {
    let base = t1.base.as_ref();
    let r2 = match (t2, base) {
        (None, _) => Q::zero(),
        (Some(y), None) if y.base.is_none() => y.scale.clone(),
        (Some(y), Some(b1)) => {
            let Some(b2) = &y.base else {
                return Ok(None);
            };
            let Some(k) = b2.log_factor(b1, b)? else {
                return Ok(None);
            };
            y.scale.div(&k, b)?
        }
        _ => return Ok(None),
    };
    if base.is_none() && !c.is_zero() {
        return Ok(None);
    }
    let Some((lcm, n1, n2, nc)) = common_integer_exponents(&t1.scale, &r2, c, b)? else {
        return Ok(None);
    };
    let mut arg = signed_pow(&t1.arg, n1, cover, b)?;
    if let Some(y) = t2
        && n2 != 0
    {
        let p2 = signed_pow(&y.arg, n2, cover, b)?;
        arg = cover.call(op::MUL, &[&arg, &p2], b)?;
    }
    if let Some(b1) = base
        && nc != 0
    {
        let pc = signed_pow(b1, nc, cover, b)?;
        arg = cover.call(op::MUL, &[&arg, &pc], b)?;
    }
    cover.compare(&arg, &Item::number(0), b)?;
    cover.compare(&arg, &Item::number(1), b)?;
    Ok(Some(LogProduct {
        scale: Q::ratio(1, i64::from(lcm))?,
        alg: None,
        top: vec![arg],
        bottom: base
            .map(|x| x.scalar_copy(b))
            .transpose()?
            .into_iter()
            .collect(),
    }))
}
