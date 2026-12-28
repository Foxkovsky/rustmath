//! Nested real logarithms `scale * log_B(inner)` (and `|...|`) up to depth 8.
//! Domain requires `inner > 0`, `B > 0`, `B != 1`; rational levels reduce
//! recursively via `log_B(inner) vs r  <=>  inner vs B^r` when `B^r in Q`.
use super::super::{Cover, Error, Item, Q, Result};
use super::{LEVEL, Log, LogKind};
use math_kernel::{Budget, op};

const MAX_NEST_DEPTH: u8 = 8;

#[derive(Debug)]
pub(super) struct NestedLog {
    pub(super) scale: Q,
    pub(super) outer_base: Option<Item>,
    pub(super) inner: Box<Log>,
    pub(super) abs: bool,
    pub(super) depth: u8,
}

fn rational_power(base: &Q, exp: &Q, b: &mut Budget) -> Result<Option<Q>> {
    if !base.sign().is_gt() {
        return Ok(None);
    }
    if exp.is_zero() {
        return Ok(Some(Q::one()));
    }
    let Some((p, q)) = exp.exponent() else {
        return Ok(None);
    };
    let root = if q == 1 {
        base.clone()
    } else {
        let Some(r) = base.exact_root(u64::from(q), b)? else {
            return Ok(None);
        };
        r
    };
    Ok(Some(root.pow(p, b)?))
}

impl NestedLog {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            scale: self.scale.mul(&Q::one(), b)?,
            outer_base: self
                .outer_base
                .as_ref()
                .map(|x| x.scalar_copy(b))
                .transpose()?,
            inner: Box::new(self.inner.duplicate(b)?),
            abs: self.abs,
            depth: self.depth,
        })
    }

    pub(super) fn wrap(
        inner: &Log,
        outer_base: Option<&Item>,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<Self> {
        let depth = inner.depth().saturating_add(1);
        if depth > MAX_NEST_DEPTH {
            return Err(Error::Unsupported("nested logarithm depth exceeds limit"));
        }
        let outer_base = outer_base.map(|x| x.scalar_copy(b)).transpose()?;
        let out = Self {
            scale: Q::one(),
            outer_base,
            inner: Box::new(inner.duplicate(b)?),
            abs: false,
            depth,
        };
        out.domain_cuts(cover, b)?;
        Ok(out)
    }

    pub(super) fn try_scale(
        name: &str,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        match (name, a, d) {
            (op::MUL, Item::Log(l), c) | (op::MUL, c, Item::Log(l)) => {
                let LogKind::Nested(n) = &l.0 else {
                    return Ok(None);
                };
                let Some(cv) = c.plain_const(b)? else {
                    return Ok(None);
                };
                let mut out = n.duplicate(b)?;
                out.scale = out.scale.mul(&cv, b)?;
                Ok(Some(out))
            }
            (op::DIV, Item::Log(l), c) => {
                let LogKind::Nested(n) = &l.0 else {
                    return Ok(None);
                };
                let Some(cv) = c.plain_const(b)? else {
                    return Ok(None);
                };
                if cv.is_zero() {
                    return Err(LEVEL);
                }
                let mut out = n.duplicate(b)?;
                out.scale = out.scale.div(&cv, b)?;
                Ok(Some(out))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        if let Some(base) = &self.outer_base {
            cover.compare(base, &Item::number(0), b)?;
            cover.compare(base, &Item::number(1), b)?;
        }
        self.inner.domain_cuts(cover, b)?;
        self.inner.compare_with_rat(&Q::zero(), cover, b)?;
        self.inner.compare_with_rat(&Q::one(), cover, b)
    }

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if self.scale.is_zero() {
            return Ok(());
        }
        if self.abs {
            if level.sign().is_lt() {
                return Ok(());
            }
            if level.is_zero() {
                return self.inner.compare_with_rat(&Q::one(), cover, b);
            }
            self.compare_signed_level(level, cover, b)?;
            return self.compare_signed_level(&level.clone().neg(), cover, b);
        }
        self.compare_signed_level(level, cover, b)
    }

    fn compare_signed_level(&self, level: &Q, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        let target = level.div(&self.scale, b)?;
        if target.is_zero() {
            return self.inner.compare_with_rat(&Q::one(), cover, b);
        }
        let Some(base) = &self.outer_base else {
            return Err(Error::Unsupported(
                "natural logarithm requires a zero rational level",
            ));
        };
        let Some(bv) = base.plain_const(b)? else {
            return Err(LEVEL);
        };
        let Some(val) = rational_power(&bv, &target, b)? else {
            return Err(LEVEL);
        };
        self.inner.compare_with_rat(&val, cover, b)
    }

    pub(super) fn compare_cuts(
        left: &Item,
        right: &Item,
        cover: &mut Cover,
        b: &mut Budget,
    ) -> Result<()> {
        match (left, right) {
            (Item::Log(l), r) if matches!(l.0, LogKind::Nested(_)) => {
                let LogKind::Nested(nl) = &l.0 else {
                    return Err(LEVEL);
                };
                if let Some(c) = r.plain_const(b)? {
                    return nl.compare_with_rat(&c, cover, b);
                }
                if let Item::Log(rl) = r
                    && let LogKind::Nested(nr) = &rl.0
                {
                    return compare_nested_pair(nl, nr, cover, b);
                }
                Err(LEVEL)
            }
            (l, Item::Log(r)) if matches!(r.0, LogKind::Nested(_)) => {
                let LogKind::Nested(nr) = &r.0 else {
                    return Err(LEVEL);
                };
                if let Some(c) = l.plain_const(b)? {
                    return nr.compare_with_rat(&c, cover, b);
                }
                Err(LEVEL)
            }
            _ => Err(LEVEL),
        }
    }
}

fn compare_nested_pair(
    l: &NestedLog,
    r: &NestedLog,
    cover: &mut Cover,
    b: &mut Budget,
) -> Result<()> {
    l.domain_cuts(cover, b)?;
    r.domain_cuts(cover, b)?;
    if l.abs || r.abs || l.scale.is_zero() || r.scale.is_zero() {
        return Err(LEVEL);
    }
    let ratio_b = match (&l.outer_base, &r.outer_base) {
        (None, None) => Q::one(),
        (Some(bl), Some(br)) => br.log_factor(bl, b)?.ok_or(LEVEL)?,
        _ => return Err(LEVEL),
    };
    let eff_r = r.scale.div(&ratio_b, b)?;
    if eff_r != l.scale {
        return Err(LEVEL);
    }
    let li = Item::Log(Box::new(l.inner.duplicate(b)?));
    let ri = Item::Log(Box::new(r.inner.duplicate(b)?));
    cover.log_order(&li, &ri, b)
}
