//! Multiplicative container for mixed signed factors (`Algebraic`, `Exp`,
//! `VarExp`, `Log`) supporting `Neg`, `Mul`, `Div`, integer `Pow`, `Abs`, and
//! comparison against zero.
use super::super::{Budget, Cover, Error, Form, Item, Q, Result};
use super::alg::{const_alg, copy_alg, is_algebraic, strict_const};
use math_kernel::op;

pub(super) const MAX_FACTORED_LEN: usize = 64;

#[derive(Debug)]
pub(in crate::lower) struct Factored {
    pub(in crate::lower) sign: i8,
    pub(in crate::lower) num: Vec<(Item, bool)>,
    pub(in crate::lower) den: Vec<(Item, bool)>,
    pub(in crate::lower) guards: Vec<Item>,
    pub(in crate::lower) invalid: bool,
    pub(in crate::lower) exact: bool,
}

fn copy_factor(item: &Item, b: &mut Budget) -> Result<Item> {
    match item {
        Item::Value(_, _) | Item::SameBase(_) | Item::Quadratic(_) => copy_alg(item, b),
        Item::Exp(e) => Ok(Item::Exp(Box::new(e.duplicate(b)?))),
        Item::SurdExp(s) => Ok(Item::SurdExp(Box::new(s.duplicate(b)?))),
        Item::VarExp(v) => Ok(Item::VarExp(Box::new(v.duplicate(b)?))),
        Item::Log(l) => Ok(Item::Log(Box::new(l.duplicate(b)?))),
        Item::LinCombo(lc) => Ok(Item::LinCombo(Box::new(lc.duplicate(b)?))),
        Item::TransRad(tr) => Ok(Item::TransRad(Box::new(tr.duplicate(b)?))),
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
        Item::SurdExp(s) => s.domain_cuts(cover, b),
        Item::VarExp(v) => v.domain_cuts(cover, b),
        Item::Log(l) => l.domain_cuts(cover, b),
        Item::LinCombo(lc) => lc.domain_cuts(cover, b),
        Item::TransRad(tr) => tr.domain_cuts(cover, b),
        _ => Err(Error::Unsupported("unsupported factored operand")),
    }
}

pub(super) fn factor_cuts(cover: &mut Cover, item: &Item, b: &mut Budget) -> Result<()> {
    match item {
        Item::Value(_, f) => {
            cover.domain(f, b)?;
            cover.add(f.numerator(), b)
        }
        Item::SameBase(sb) => sb.cuts(cover, b),
        Item::Quadratic(q) => q.cuts(cover, b),
        Item::Exp(e) => e.cuts(cover, b),
        Item::SurdExp(s) => s.cuts(cover, b),
        Item::VarExp(v) => v.domain_cuts(cover, b),
        Item::Log(l) => l.cuts(cover, b),
        Item::LinCombo(lc) => lc.cuts(cover, b),
        Item::TransRad(tr) => tr.cuts(cover, b),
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
            exact: self.exact,
        })
    }

    pub(in crate::lower) fn from_item(item: &Item, b: &mut Budget) -> Result<Self> {
        if let Item::Factored(f) = item {
            return f.duplicate(b);
        }
        if let Some(c) = strict_const(item, b)? {
            let (sign, num) = if c.is_zero() {
                (0, Vec::new())
            } else if c.is_one() {
                (1, Vec::new())
            } else if c == Q::from(-1) {
                (-1, Vec::new())
            } else {
                (1, vec![(copy_factor(item, b)?, false)])
            };
            return Ok(Self {
                sign,
                num,
                den: Vec::new(),
                guards: Vec::new(),
                invalid: false,
                exact: true,
            });
        }
        Ok(Self {
            sign: 1,
            num: vec![(copy_factor(item, b)?, false)],
            den: Vec::new(),
            guards: Vec::new(),
            invalid: false,
            exact: !matches!(
                item,
                Item::Log(l) if matches!(l.as_ref(), super::super::logarithm::Log::Prod(_))
            ),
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
            a.exact = false;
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
        a.exact &= d.exact;
        a.num.extend(d.num);
        a.den.extend(d.den);
        a.guards.extend(d.guards);
        if a.num.len() + a.den.len() + a.guards.len() > MAX_FACTORED_LEN {
            return Err(Error::Unsupported("factored term count limit"));
        }
        Ok(a)
    }

    // (N/D) ± C and C ± (N/D). Keep D even if every term in the new
    // numerator cancels, since its zero set still excludes inputs.
    fn quotient_sum(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        use super::LinCombo;
        let simple = |v: &Item| is_algebraic(v) || matches!(v, Item::Exp(e) if e.is_monomial());
        let (q, c, reverse) = if simple(rhs) {
            (lhs, rhs, false)
        } else if simple(lhs) {
            (rhs, lhs, true)
        } else {
            return Ok(None);
        };
        let (source, expanded);
        let (n, d, sign, invalid) = match q {
            Item::Factored(f) if f.exact && f.guards.is_empty() => {
                let [(d @ (Item::LinCombo(_) | Item::Exp(_)), false)] = f.den.as_slice() else {
                    return Ok(None);
                };
                let n = match f.num.as_slice() {
                    [] => {
                        source = const_alg(Q::one());
                        &source
                    }
                    [(n, false)] => n,
                    _ => return Ok(None),
                };
                (n, d, f.sign, f.invalid)
            }
            Item::Exp(e) if !e.den.is_constant() => {
                e.domain_cuts(cover, b)?;
                let mut n = e.duplicate(b)?;
                let mut d = super::Exp::constant_like(Q::one(), e, b)?;
                n.guards.clear();
                std::mem::swap(&mut d.num, &mut n.den);
                source = Item::Exp(Box::new(n));
                expanded = Item::Exp(Box::new(d));
                (&source, &expanded, 1, e.invalid)
            }
            _ => return Ok(None),
        };
        let Some(d) = LinCombo::from_item(cover, d, b)? else {
            return Ok(None);
        };
        let d = &Item::LinCombo(Box::new(d));
        let Some(mut sum) = LinCombo::from_item(cover, n, b)? else {
            return Ok(None);
        };
        match sign {
            -1 => sum = sum.negate(cover, b)?,
            0 => sum.terms.clear(),
            _ => {}
        }
        let n = Item::LinCombo(Box::new(sum));
        let product = LinCombo::combine(cover, op::MUL, d, c, b)?;
        let (x, y) = if reverse {
            (&product, &n)
        } else {
            (&n, &product)
        };
        let top = LinCombo::combine(cover, name, x, y, b)?;
        let mut out = Self::combine(op::DIV, &top, d, b)?;
        out.invalid |= invalid;
        Ok(Some(out))
    }

    pub(in crate::lower) fn try_add_sub(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        if let Some(result) = Self::quotient_sum(cover, name, lhs, rhs, b)? {
            return Ok(Some(result));
        }
        super::factored_add::try_add_sub(cover, name, lhs, rhs, b)
    }

    pub(in crate::lower) fn negate(mut self) -> Self {
        self.sign = -self.sign;
        self
    }

    pub(in crate::lower) fn int_power(mut self, k: i64, b: &mut Budget) -> Result<Self> {
        if k != 1 {
            self.exact = false;
        }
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
        if let Some(diff) = Self::try_add_sub(cover, op::SUB, a, d, b)? {
            return diff.cuts(cover, b);
        }
        if let Some(diff) = super::super::logarithm::try_log_quotient_sum(cover, op::SUB, a, d, b)?
        {
            return match diff {
                Item::Factored(f) => f.cuts(cover, b),
                _ => Ok(()),
            };
        }
        super::LinCombo::compare(cover, a, d, b)
    }
}
