//! Exact partial rational functions. Every cancellation leaves a guard
//! for the original denominator, even after subsequent substitutions.

use crate::{Error, Poly, Q, Result};
use math_kernel::Budget;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fraction {
    numerator: Poly,
    denominator: Poly,
    nonzero: BTreeSet<Poly>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Binary {
    Add,
    Subtract,
    Multiply,
    Divide,
}

impl Fraction {
    pub fn polynomial(value: Poly) -> Self {
        Self {
            numerator: value,
            denominator: Poly::one(),
            nonzero: BTreeSet::new(),
        }
    }
    pub fn constant(value: Q) -> Self {
        Self::polynomial(Poly::constant(value))
    }
    pub fn numerator(&self) -> &Poly {
        &self.numerator
    }
    pub fn denominator(&self) -> &Poly {
        &self.denominator
    }
    pub fn guards(&self) -> impl Iterator<Item = &Poly> {
        self.nonzero.iter()
    }
    pub fn nowhere(&self) -> bool {
        self.nonzero.iter().any(Poly::is_zero)
    }

    pub fn value(&self, point: &Q, b: &mut Budget) -> Result<Option<Q>> {
        for guard in &self.nonzero {
            if guard.eval(point, b)?.is_zero() {
                return Ok(None);
            }
        }
        self.reduced_value(point, b)
    }

    pub(super) fn reduced_value(&self, point: &Q, b: &mut Budget) -> Result<Option<Q>> {
        let d = self.denominator.eval(point, b)?;
        if d.is_zero() {
            return Ok(None);
        }
        Ok(Some(self.numerator.eval(point, b)?.div(&d, b)?))
    }

    pub fn as_scalar(&self, b: &mut Budget) -> Result<Option<Q>> {
        if !self.nonzero.is_empty()
            || !self.numerator.is_constant()
            || !self.denominator.is_constant()
        {
            return Ok(None);
        }
        self.value(&Q::zero(), b)
    }

    fn exclude(&mut self, poly: &Poly, b: &mut Budget) -> Result<()> {
        if poly.is_constant() && !poly.is_zero() {
            return Ok(());
        }
        b.reserve(128)?;
        self.nonzero.insert(poly.monic(b)?);
        Ok(())
    }

    /// Keep a strict operand domain even when its value is unused.
    pub(crate) fn require(&mut self, operand: &Self, b: &mut Budget) -> Result<()> {
        b.reserve(operand.nonzero.len().saturating_mul(96))?;
        b.work(operand.nonzero.len() as u64)?;
        self.nonzero.extend(operand.nonzero.iter().cloned());
        self.exclude(&operand.denominator, b)
    }

    /// The denominator is monic. A nowhere-defined term has the placeholder
    /// value zero and the unsatisfiable guard 0 != 0.
    fn normalize(mut self, b: &mut Budget) -> Result<Self> {
        if self.denominator.is_zero() || self.nowhere() {
            // The final domain is empty, but replay still evaluates each
            // original operand. Its nonconstant exclusions need boundaries.
            self.nonzero.insert(Poly::zero());
            self.numerator = Poly::zero();
            self.denominator = Poly::one();
            return Ok(self);
        }
        if self.denominator.is_one() {
            return Ok(self);
        }
        let common = self.numerator.gcd(&self.denominator, b)?;
        let d = self.denominator.exact_div(&common, b)?;
        let unit = Q::one().div(d.leading().ok_or(Error::DivisionByZero)?, b)?;
        self.numerator = self.numerator.exact_div(&common, b)?.scale(&unit, b)?;
        self.denominator = d.scale(&unit, b)?;
        Ok(self)
    }

    pub fn combine(&self, op: Binary, rhs: &Self, b: &mut Budget) -> Result<Self> {
        let (a, c) = (&self.numerator, &self.denominator);
        let (x, y) = (&rhs.numerator, &rhs.denominator);
        let (n, d) = match op {
            Binary::Add => (a.mul(y, b)?.add(&c.mul(x, b)?, b)?, c.mul(y, b)?),
            Binary::Subtract => (a.mul(y, b)?.sub(&c.mul(x, b)?, b)?, c.mul(y, b)?),
            Binary::Multiply => (a.mul(x, b)?, c.mul(y, b)?),
            Binary::Divide => (a.mul(y, b)?, c.mul(x, b)?),
        };
        let count = self.nonzero.len().saturating_add(rhs.nonzero.len());
        b.work(count as u64)?;
        b.reserve(count.saturating_mul(96))?;
        let mut out = Self {
            numerator: n,
            denominator: d,
            nonzero: self.nonzero.union(&rhs.nonzero).cloned().collect(),
        };
        if op == Binary::Divide {
            out.exclude(x, b)?;
        }
        out.normalize(b)
    }

    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(self.nonzero.len().saturating_mul(96))?;
        b.work(self.nonzero.len() as u64)?;
        Ok(self.clone())
    }

    pub fn pow(&self, exponent: i64, b: &mut Budget) -> Result<Self> {
        let mut f = self.duplicate(b)?;
        if exponent <= 0 {
            f.exclude(&self.numerator, b)?;
        }
        if f.nowhere() {
            return f.normalize(b);
        }
        if exponent < 0 {
            std::mem::swap(&mut f.numerator, &mut f.denominator);
        }
        f.numerator = f.numerator.pow(exponent.unsigned_abs(), b)?;
        f.denominator = f.denominator.pow(exponent.unsigned_abs(), b)?;
        f.normalize(b)
    }

    pub fn neg(&self, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            numerator: self.numerator.neg(b)?,
            ..self.duplicate(b)?
        })
    }

    /// Quotient rule applied on the source domain. A point removed by
    /// cancellation remains unavailable to the derivative.
    pub fn derivative(&self, b: &mut Budget) -> Result<Self> {
        let p = &self.numerator;
        let q = &self.denominator;
        let numerator = p
            .derivative(b)?
            .mul(q, b)?
            .sub(&p.mul(&q.derivative(b)?, b)?, b)?;
        let denominator = q.mul(q, b)?;
        b.reserve(self.nonzero.len().saturating_mul(96))?;
        Self {
            numerator,
            denominator,
            nonzero: self.nonzero.clone(),
        }
        .normalize(b)
    }
}

/// Lift values with one common polynomial denominator. The caller must
/// preserve restrictions at all original holes and poles separately.
pub(crate) fn clear_denominators(values: &[Fraction], b: &mut Budget) -> Result<(Vec<Poly>, Poly)> {
    b.work(values.len() as u64)?;
    b.reserve(values.len().saturating_mul(size_of::<Poly>()))?;
    let mut denominator = Poly::one();
    for sample in values {
        let d = sample.denominator();
        if *d != denominator && !d.is_one() {
            let g = d.gcd(&denominator, b)?;
            denominator = denominator.mul(&d.exact_div(&g, b)?, b)?;
        }
    }
    let mut f = Vec::with_capacity(values.len());
    for sample in values {
        if &denominator == sample.denominator() {
            f.push(sample.numerator().clone());
        } else {
            let q = denominator.exact_div(sample.denominator(), b)?;
            f.push(sample.numerator().mul(&q, b)?);
        }
    }
    Ok((f, denominator))
}
