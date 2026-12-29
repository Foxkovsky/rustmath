//! Order in a finite tower of quadratic extensions over Q[x].
//!
//! A generator z_i has square G_i in the earlier generators. A mask
//! represents a square-free product of generators. Equalities such as
//! sqrt(x^2) = x may hold on only one branch, so never divide by a
//! conjugate or assume that a nonzero formal element is invertible.
use super::{Budget, Cover, Error, Form, Item, Poly, Q, Result};
use math_kernel::op;
use std::collections::BTreeMap;

const HEIGHT: usize = 6;
const DEPTH: Error = Error::Unsupported("too many quadratic generators");

#[derive(Default, Debug, PartialEq, Eq)]
pub(super) struct Sum(pub(super) BTreeMap<u8, Poly>);

impl Sum {
    fn term(mask: u8, value: Poly, b: &mut Budget) -> Result<Self> {
        let mut out = Self::default();
        out.insert(mask, value, b)?;
        Ok(out)
    }

    fn insert(&mut self, mask: u8, mut p: Poly, b: &mut Budget) -> Result<()> {
        b.work(1)?;
        if let Some(old) = self.0.remove(&mask) {
            p = old.add(&p, b)?;
        }
        if !p.is_zero() {
            b.reserve(96)?;
            self.0.insert(mask, p);
        }
        Ok(())
    }

    fn remap(&self, images: &[u8; HEIGHT], b: &mut Budget) -> Result<Self> {
        let mut out = Self::default();
        for (&mask, p) in &self.0 {
            let mut bits = mask;
            let mut target = 0;
            while bits != 0 {
                target |= images[bits.trailing_zeros() as usize];
                bits &= bits - 1;
            }
            if target.count_ones() != mask.count_ones() {
                return Err(Error::Invariant("non-injective quadratic embedding"));
            }
            out.insert(target, p.clone(), b)?;
        }
        Ok(out)
    }

    fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.work(self.0.len() as u64)?;
        b.reserve(96 * self.0.len())?;
        Ok(Self(self.0.clone()))
    }

    fn combine(mut self, rhs: Self, minus: bool, b: &mut Budget) -> Result<Self> {
        for (mask, p) in rhs.0 {
            self.insert(mask, if minus { p.neg(b)? } else { p }, b)?;
        }
        Ok(self)
    }

    /// Repeated factors become their squares, from the highest level
    /// downwards. Each replacement uses only strictly lower generators.
    fn mul(&self, other: &Self, squares: &[Generator], b: &mut Budget) -> Result<Self> {
        let mut out = Self::default();
        for (&i, p) in &self.0 {
            for (&j, q) in &other.0 {
                let mut repeat = i & j;
                let coefficient = p.mul(q, b)?;
                if repeat == 0 {
                    out.insert(i ^ j, coefficient, b)?;
                    continue;
                }
                let mut term = Self::term(i ^ j, coefficient, b)?;
                while repeat != 0 {
                    let k = repeat.ilog2() as usize;
                    repeat ^= 1 << k;
                    term = term.mul(&squares[k].square, &squares[..k], b)?;
                }
                out = out.combine(term, false, b)?;
            }
        }
        Ok(out)
    }

    fn power(&self, mut n: u64, squares: &[Generator], b: &mut Budget) -> Result<Self> {
        let mut base = self.duplicate(b)?;
        let mut acc = Self::term(0, Poly::one(), b)?;
        while n != 0 {
            if n % 2 == 1 {
                acc = acc.mul(&base, squares, b)?;
            }
            n >>= 1;
            if n != 0 {
                base = base.mul(&base, squares, b)?;
            }
        }
        Ok(acc)
    }

    fn subst_affine(&mut self, p: i64, k: i64, q: u32, b: &mut Budget) -> Result<bool> {
        let mut out = Self::default();
        for (&mask, poly) in &self.0 {
            let Some(next) = super::logarithm::poly::subst_affine(poly, p, k, q, b)? else {
                return Ok(false);
            };
            out.insert(mask, next, b)?;
        }
        *self = out;
        Ok(true)
    }

    /// To order U + V z it suffices to separate U, V and U² - G V².
    /// The sign of z was separated when the generator was created.
    fn cuts_with<F>(&self, squares: &[Generator], emit: &mut F, b: &mut Budget) -> Result<()>
    where
        F: FnMut(&Poly, &mut Budget) -> Result<()>,
    {
        let Some((&top, p)) = self.0.last_key_value() else {
            return Ok(());
        };
        if top == 0 {
            return emit(p, b);
        }
        let k = top.ilog2() as usize;
        let bit = 1 << k;
        let (mut u, mut v) = (Self::default(), Self::default());
        for (&mask, p) in &self.0 {
            if mask < bit {
                u.insert(mask, p.clone(), b)?;
            } else {
                v.insert(mask ^ bit, p.clone(), b)?;
            }
        }
        let lower = &squares[..k];
        v.cuts_with(lower, emit, b)?;
        if u.0.is_empty() {
            return Ok(());
        }
        u.cuts_with(lower, emit, b)?;
        let vv = v.mul(&v, lower, b)?.mul(&squares[k].square, lower, b)?;
        u.mul(&u, lower, b)?
            .combine(vv, true, b)?
            .cuts_with(lower, emit, b)
    }

    fn cuts(&self, squares: &[Generator], cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.cuts_with(squares, &mut |p, b| cover.add(p, b), b)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Generator {
    pub(super) square: Sum,
    pub(super) denominator: Sum,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Quotient {
    pub(super) squares: Vec<Generator>,
    pub(super) num: Sum,
    pub(super) den: Sum,
}

impl Quotient {
    pub(super) fn constant_rational(&self, b: &mut Budget) -> Result<Option<Q>> {
        if self.num.0.is_empty() {
            return Ok(Some(Q::zero()));
        }
        if self.num.0.len() == 1
            && self.den.0.len() == 1
            && let (Some(p), Some(q)) = (self.num.0.get(&0), self.den.0.get(&0))
            && let (Some(lp), Some(lq)) = (p.leading(), q.leading())
            && !lq.is_zero()
        {
            let ratio = lp.div(lq, b)?;
            if q.scale(&ratio, b)? == *p {
                return Ok(Some(ratio));
            }
        }
        Ok(None)
    }

    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(128 + self.squares.len() * size_of::<Generator>())?;
        let mut squares = Vec::with_capacity(self.squares.len());
        for g in &self.squares {
            squares.push(Generator {
                square: g.square.duplicate(b)?,
                denominator: g.denominator.duplicate(b)?,
            });
        }
        Ok(Self {
            squares,
            num: self.num.duplicate(b)?,
            den: self.den.duplicate(b)?,
        })
    }

    fn adjoin(&mut self, g: Generator, b: &mut Budget) -> Result<u8> {
        b.work((1 + self.squares.len() * (g.square.0.len() + g.denominator.0.len())) as u64)?;
        if let Some(i) = self.squares.iter().position(|v| *v == g) {
            return Ok(1 << i);
        }
        if self.squares.len() >= HEIGHT {
            return Err(DEPTH);
        }
        b.reserve(2 * size_of::<Generator>())?;
        let bit = 1 << self.squares.len();
        self.squares.push(g);
        Ok(bit)
    }

    fn embed(&mut self, other: Self, b: &mut Budget) -> Result<(Sum, Sum)> {
        let mut images = [0; HEIGHT];
        for (i, g) in other.squares.into_iter().enumerate() {
            let square = g.square.remap(&images, b)?;
            let denominator = g.denominator.remap(&images, b)?;
            images[i] = self.adjoin(
                Generator {
                    square,
                    denominator,
                },
                b,
            )?;
        }
        Ok((other.num.remap(&images, b)?, other.den.remap(&images, b)?))
    }

    pub(super) fn from_polys(num: Poly, den: Poly, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            squares: Vec::new(),
            num: Sum::term(0, num, b)?,
            den: Sum::term(0, den, b)?,
        })
    }

    pub(super) fn subst_affine(&mut self, p: i64, k: i64, q: u32, b: &mut Budget) -> Result<bool> {
        if !self.num.subst_affine(p, k, q, b)? || !self.den.subst_affine(p, k, q, b)? {
            return Ok(false);
        }
        for g in &mut self.squares {
            if !g.square.subst_affine(p, k, q, b)? || !g.denominator.subst_affine(p, k, q, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn cuts_with<F>(&self, emit: &mut F, b: &mut Budget) -> Result<()>
    where
        F: FnMut(&Poly, &mut Budget) -> Result<()>,
    {
        self.num.cuts_with(&self.squares, emit, b)
    }

    pub(super) fn den_cuts_with<F>(&self, emit: &mut F, b: &mut Budget) -> Result<()>
    where
        F: FnMut(&Poly, &mut Budget) -> Result<()>,
    {
        self.den.cuts_with(&self.squares, emit, b)
    }

    pub(super) fn cuts(&self, c: &mut Cover, b: &mut Budget) -> Result<()> {
        self.num.cuts(&self.squares, c, b)
    }

    pub(super) fn negative(mut self, b: &mut Budget) -> Result<Self> {
        self.num = Sum::default().combine(self.num, true, b)?;
        Ok(self)
    }

    /// For sqrt(A/B) take z = B sqrt(A/B), with z² = AB and
    /// sign(z) = sign(B) at positive arguments. For |A/B| use z² = A².
    /// Both operations keep the denominator and all original guards.
    pub(super) fn root_with<F>(mut self, abs: bool, emit: &mut F, b: &mut Budget) -> Result<Self>
    where
        F: FnMut(&Poly, &mut Budget) -> Result<()>,
    {
        match self.cuts_with(emit, b) {
            Ok(()) => {}
            Err(Error::Unsupported(_)) if abs => {}
            Err(e) => return Err(e),
        }
        let rhs = if abs { &self.num } else { &self.den };
        let g = self.num.mul(rhs, &self.squares, b)?;
        let bit = self.adjoin(
            Generator {
                square: g,
                denominator: self.den.duplicate(b)?,
            },
            b,
        )?;
        self.num = Sum::term(bit, Poly::one(), b)?;
        Ok(self)
    }

    fn root(self, abs: bool, c: &mut Cover, b: &mut Budget) -> Result<Self> {
        c.needs_sign_domain = true;
        self.root_with(abs, &mut |p, b| c.add(p, b), b)
    }

    pub(super) fn power_with<F>(
        mut self,
        p: i64,
        q: u32,
        emit: &mut F,
        b: &mut Budget,
    ) -> Result<Self>
    where
        F: FnMut(&Poly, &mut Budget) -> Result<()>,
    {
        if !q.is_power_of_two() {
            return Err(Error::Unsupported("expected a dyadic exponent"));
        }
        if p <= 0 {
            self.cuts_with(emit, b)?;
            std::mem::swap(&mut self.num, &mut self.den);
        }
        for _ in 0..q.trailing_zeros() {
            self = self.root_with(false, emit, b)?;
        }
        if p.unsigned_abs() != 1 {
            self.num = self.num.power(p.unsigned_abs(), &self.squares, b)?;
            self.den = self.den.power(p.unsigned_abs(), &self.squares, b)?;
        }
        Ok(self)
    }

    fn power(self, p: i64, q: u32, c: &mut Cover, b: &mut Budget) -> Result<Self> {
        if q > 1 {
            c.needs_sign_domain = true;
        }
        self.power_with(p, q, &mut |poly, b| c.add(poly, b), b)
    }

    fn combine(self, op: &str, rhs: &Item, c: &mut Cover, b: &mut Budget) -> Result<Self> {
        let other = c.extend(rhs, b)?;
        self.combine_quotient(op, other, c, b)
    }

    /// Build `|H|^(1/k)` (`mode == 0`), `H^(1/k)` (`mode > 0`), or `(-H)^(1/k)` (`mode < 0`)
    /// for a power-of-two index `k` when promoting `SameBase` into the quadratic tower.
    pub(super) fn from_base_root(
        base: &super::Fraction,
        k: u32,
        mode: i8,
        c: &mut Cover,
        b: &mut Budget,
    ) -> Result<Self> {
        let mut out = Self {
            squares: Vec::new(),
            num: Sum::term(0, base.numerator().clone(), b)?,
            den: Sum::term(0, base.denominator().clone(), b)?,
        };
        if mode == 0 {
            out = out.root(true, c, b)?;
        } else if mode < 0 {
            out = out.negative(b)?;
        }
        out.power(1, k, c, b)
    }

    /// Evaluate `num(self) / den(self)` by Horner and emit cuts for every guard.
    pub(super) fn eval_rational(
        &self,
        num: &Poly,
        den: &Poly,
        guards: &[Poly],
        c: &mut Cover,
        b: &mut Budget,
    ) -> Result<Self> {
        let eval_poly = |p: &Poly, c: &mut Cover, b: &mut Budget| -> Result<Self> {
            let mut acc = Self {
                squares: Vec::new(),
                num: Sum::default(),
                den: Sum::term(0, Poly::one(), b)?,
            };
            for coeff in p.coefficients().iter().rev() {
                acc = acc.combine_quotient(op::MUL, self.duplicate(b)?, c, b)?;
                if !coeff.is_zero() {
                    let term = Self {
                        squares: Vec::new(),
                        num: Sum::term(0, Poly::constant(coeff.clone()), b)?,
                        den: Sum::term(0, Poly::one(), b)?,
                    };
                    acc = acc.combine_quotient(op::ADD, term, c, b)?;
                }
            }
            Ok(acc)
        };
        for g in guards {
            eval_poly(g, c, b)?.cuts(c, b)?;
        }
        let n = eval_poly(num, c, b)?;
        let d = eval_poly(den, c, b)?;
        n.combine_quotient(op::DIV, d, c, b)
    }

    pub(super) fn combine_quotient_with<F>(
        mut self,
        op: &str,
        rhs: Self,
        emit: &mut F,
        b: &mut Budget,
    ) -> Result<Self>
    where
        F: FnMut(&Poly, &mut Budget) -> Result<()>,
    {
        let (mut r, mut s) = self.embed(rhs, b)?;
        let g = &self.squares;
        if op == op::DIV {
            r.cuts_with(g, emit, b)?;
            std::mem::swap(&mut r, &mut s);
        }
        self.num = if op == op::MUL || op == op::DIV {
            self.num.mul(&r, g, b)?
        } else {
            self.num
                .mul(&s, g, b)?
                .combine(self.den.mul(&r, g, b)?, op == op::SUB, b)?
        };
        self.den = self.den.mul(&s, g, b)?;
        Ok(self)
    }

    fn combine_quotient(self, op: &str, rhs: Self, c: &mut Cover, b: &mut Budget) -> Result<Self> {
        self.combine_quotient_with(op, rhs, &mut |p, b| c.add(p, b), b)
    }
}

impl Cover {
    pub(super) fn extend(&mut self, a: &Item, b: &mut Budget) -> Result<Quotient> {
        let Item::Value(form, f) = a else {
            return match a {
                Item::Quadratic(x) => x.duplicate(b),
                Item::SameBase(sb) => sb
                    .to_quadratic(self, b)?
                    .ok_or(Error::Unsupported("non-dyadic same-base expression")),
                _ => Err(Error::Unsupported("expected a scalar")),
            };
        };
        self.domain(f, b)?;
        let mut out = Quotient {
            squares: Vec::new(),
            num: Sum::term(0, f.numerator().clone(), b)?,
            den: Sum::term(0, f.denominator().clone(), b)?,
        };
        if *form == Form::PLAIN {
            return Ok(out);
        }
        let [lo, hi] = form.signs;
        if lo != 0 && hi != 0 {
            if lo != hi {
                return Err(Error::Unsupported("signed non-quadratic branch"));
            }
            out = out.root(true, self, b)?;
        } else if lo != 0 {
            out = out.negative(b)?;
        }
        let out = out.power(i64::from(form.a), form.b, self, b)?;
        if lo < 0 || hi < 0 {
            out.negative(b)
        } else {
            Ok(out)
        }
    }

    pub(super) fn quadratic(
        &mut self,
        name: &str,
        a: &Item,
        rhs: Option<&Item>,
        b: &mut Budget,
    ) -> Result<Item> {
        let x = self.extend(a, b)?;
        let z = match (name, rhs) {
            (op::ADD | op::SUB | op::MUL | op::DIV, Some(d)) => x.combine(name, d, self, b)?,
            (op::SQRT, None) => x.root(false, self, b)?,
            (op::ABS, None) => x.root(true, self, b)?,
            (op::NEG, None) => x.negative(b)?,
            _ => return Err(Error::Unsupported("unsupported quadratic operation")),
        };
        Ok(Item::Quadratic(Box::new(z)))
    }

    pub(super) fn raise_sum(&mut self, x: &Quotient, p: &Q, b: &mut Budget) -> Result<Item> {
        let (p, q) = p
            .exponent()
            .ok_or(Error::Unsupported("quadratic exponent out of range"))?;
        let out = x.duplicate(b)?.power(p, q, self, b)?;
        Ok(Item::Quadratic(Box::new(out)))
    }
}
