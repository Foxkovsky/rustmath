//! Multiplicative container for mixed signed factors (`Algebraic`, `Exp`,
//! `VarExp`, `Log`) supporting `Neg`, `Mul`, `Div`, integer `Pow`, `Abs`, and
//! comparison against zero.
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Q, Result};
use super::alg::{copy_alg, strict_const};
use math_kernel::op;

const MAX_FACTORED_LEN: usize = 64;

#[derive(Debug)]
pub(in crate::lower) struct Factored {
    pub(super) sign: i8,
    pub(super) num: Vec<(Item, bool)>,
    pub(super) den: Vec<(Item, bool)>,
    pub(super) guards: Vec<Item>,
    pub(super) invalid: bool,
}

fn copy_factor(item: &Item, b: &mut Budget) -> Result<Item> {
    match item {
        Item::Value(_, _) | Item::SameBase(_) | Item::Quadratic(_) => copy_alg(item, b),
        Item::Exp(e) => Ok(Item::Exp(Box::new(e.duplicate(b)?))),
        _ => Err(Error::Unsupported("unsupported factored operand")),
    }
}

fn factor_domain_cuts(cover: &mut Cover, item: &Item, b: &mut Budget) -> Result<()> {
    match item {
        Item::Value(_, f) => {
            cover.domain(f, b)?;
            if !matches!(item, Item::Value(Form::PLAIN, _)) {
                cover.add(f.numerator(), b)?;
                cover.needs_sign_domain = true;
            }
            Ok(())
        }
        Item::SameBase(sb) => sb.domain_cuts(cover, b),
        Item::Quadratic(q) => q.cuts(cover, b),
        Item::Exp(e) => e.domain_cuts(cover, b),
        _ => Err(Error::Unsupported("unsupported factored operand")),
    }
}

fn factor_cuts(cover: &mut Cover, item: &Item, b: &mut Budget) -> Result<()> {
    match item {
        Item::Value(_, f) => {
            cover.domain(f, b)?;
            cover.add(f.numerator(), b)
        }
        Item::SameBase(sb) => sb.cuts(cover, b),
        Item::Quadratic(q) => q.cuts(cover, b),
        Item::Exp(e) => e.cuts(cover, b),
        _ => Err(Error::Unsupported("unsupported factored operand")),
    }
}

impl Factored {
    pub(in crate::lower) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        let copy_pairs = |xs: &[(Item, bool)], b: &mut Budget| -> Result<Vec<(Item, bool)>> {
            xs.iter()
                .map(|(x, even)| Ok((copy_factor(x, b)?, *even)))
                .collect()
        };
        let copy_list = |xs: &[Item], b: &mut Budget| -> Result<Vec<Item>> {
            xs.iter().map(|x| copy_factor(x, b)).collect()
        };
        Ok(Self {
            sign: self.sign,
            num: copy_pairs(&self.num, b)?,
            den: copy_pairs(&self.den, b)?,
            guards: copy_list(&self.guards, b)?,
            invalid: self.invalid,
        })
    }

    pub(in crate::lower) fn from_item(item: &Item, b: &mut Budget) -> Result<Self> {
        if let Item::Factored(f) = item {
            return f.duplicate(b);
        }
        if let Some(c) = strict_const(item, b)? {
            if c.is_zero() {
                return Ok(Self {
                    sign: 0,
                    num: Vec::new(),
                    den: Vec::new(),
                    guards: Vec::new(),
                    invalid: false,
                });
            }
            return Ok(Self {
                sign: if c.sign().is_lt() { -1 } else { 1 },
                num: Vec::new(),
                den: Vec::new(),
                guards: Vec::new(),
                invalid: false,
            });
        }
        Ok(Self {
            sign: 1,
            num: vec![(copy_factor(item, b)?, false)],
            den: Vec::new(),
            guards: Vec::new(),
            invalid: false,
        })
    }

    pub(in crate::lower) fn combine(
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Self> {
        let mut a = Self::from_item(lhs, b)?;
        let mut d = Self::from_item(rhs, b)?;
        let div = name == op::DIV;
        if div && d.sign == 0 {
            a.invalid = true;
            return Ok(a);
        }
        if div {
            for (g, _) in &d.den {
                a.guards.push(copy_factor(g, b)?);
            }
            std::mem::swap(&mut d.num, &mut d.den);
        }
        a.invalid |= d.invalid;
        a.sign *= d.sign;
        a.num.extend(d.num);
        a.den.extend(d.den);
        a.guards.extend(d.guards);
        if a.num.len() + a.den.len() + a.guards.len() > MAX_FACTORED_LEN {
            return Err(Error::Unsupported("factored term count limit"));
        }
        Ok(a)
    }

    pub(in crate::lower) fn negate(mut self) -> Self {
        self.sign = -self.sign;
        self
    }

    pub(in crate::lower) fn int_power(mut self, k: i64, b: &mut Budget) -> Result<Self> {
        if k == 0 {
            if self.sign == 0 {
                self.invalid = true;
                return Ok(self);
            }
            self.guards.extend(self.num.drain(..).map(|(x, _)| x));
            self.guards.extend(self.den.drain(..).map(|(x, _)| x));
            self.sign = 1;
            return Ok(self);
        }
        if k < 0 {
            if self.sign == 0 {
                self.invalid = true;
                return Ok(self);
            }
            for (g, _) in &self.den {
                self.guards.push(copy_factor(g, b)?);
            }
            std::mem::swap(&mut self.num, &mut self.den);
        }
        if k % 2 == 0 {
            self.sign = self.sign.abs();
            for (_, even) in &mut self.num {
                *even = true;
            }
            for (_, even) in &mut self.den {
                *even = true;
            }
        }
        Ok(self)
    }

    pub(in crate::lower) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        for (f, _) in &self.num {
            factor_domain_cuts(cover, f, b)?;
        }
        for (f, _) in &self.den {
            factor_cuts(cover, f, b)?;
        }
        for f in &self.guards {
            factor_cuts(cover, f, b)?;
        }
        Ok(())
    }

    pub(in crate::lower) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        for (f, _) in self.num.iter().chain(&self.den) {
            factor_cuts(cover, f, b)?;
        }
        for f in &self.guards {
            factor_cuts(cover, f, b)?;
        }
        Ok(())
    }

    pub(in crate::lower) fn compare(
        cover: &mut Cover,
        a: &Item,
        d: &Item,
        b: &mut Budget,
    ) -> Result<()> {
        let is_zero = |x: &Item, b: &mut Budget| -> Result<bool> {
            Ok(
                matches!(x, Item::Value(Form::PLAIN, f) if f.as_scalar(b)?.is_some_and(|q| q.is_zero())),
            )
        };
        if let Item::Factored(f) = a
            && is_zero(d, b)?
        {
            return f.cuts(cover, b);
        }
        if let Item::Factored(f) = d
            && is_zero(a, b)?
        {
            return f.cuts(cover, b);
        }
        // Comparing two non-zero items involving Factored: only exact constant-zero RHS supported.
        let _ = (Fraction::constant(Q::zero()), op::MUL);
        Err(Error::Unsupported(
            "factored exponential comparison requires a zero side",
        ))
    }
}
