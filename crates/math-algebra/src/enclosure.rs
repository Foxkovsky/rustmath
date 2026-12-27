//! Closed rational enclosures with outward error bounds.
//!
//! Every operation requires its operands to be defined throughout their
//! boxes. No rounding through a binary floating-point type occurs here.

use crate::{Budget, Error, Poly, Q, Result};
use std::cmp::Ordering;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Enclosure {
    lower: Q,
    upper: Q,
}

impl Enclosure {
    pub fn new(lower: Q, upper: Q) -> Result<Self> {
        if lower > upper {
            return Err(Error::Unsupported("reversed interval endpoints"));
        }
        Ok(Self { lower, upper })
    }

    pub fn point(value: Q) -> Self {
        Self {
            lower: value.clone(),
            upper: value,
        }
    }

    pub fn lower(&self) -> &Q {
        &self.lower
    }
    pub fn upper(&self) -> &Q {
        &self.upper
    }
    pub fn contains(&self, x: &Q) -> bool {
        &self.lower <= x && x <= &self.upper
    }

    /// A box that straddles or only touches zero gives no exact sign,
    /// unless it is the singleton zero.
    pub fn sign(&self) -> Option<Ordering> {
        let s = self.lower.sign();
        (s == self.upper.sign()).then_some(s)
    }

    pub fn width(&self, b: &mut Budget) -> Result<Q> {
        self.upper.sub(&self.lower, b)
    }
    pub fn midpoint(&self, b: &mut Budget) -> Result<Q> {
        self.lower.midpoint(&self.upper, b)
    }
    pub fn intersection(&self, other: &Self) -> Option<Self> {
        let lower = self.lower().max(other.lower());
        let upper = self.upper().min(other.upper());
        (lower <= upper).then(|| Self {
            lower: lower.clone(),
            upper: upper.clone(),
        })
    }
    pub fn add(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Self::new(
            self.lower.add(&other.lower, b)?,
            self.upper.add(&other.upper, b)?,
        )
    }
    pub fn sub(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        Self::new(
            self.lower.sub(&other.upper, b)?,
            self.upper.sub(&other.lower, b)?,
        )
    }
    pub fn mul(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        let products = [
            self.lower.mul(&other.lower, b)?,
            self.lower.mul(&other.upper, b)?,
            self.upper.mul(&other.lower, b)?,
            self.upper.mul(&other.upper, b)?,
        ];
        let [a, u, c, d] = products;
        let lo = (&a).min(&u).min(&c).min(&d).clone();
        Self::new(lo, a.max(u).max(c).max(d))
    }
    pub fn div(&self, other: &Self, b: &mut Budget) -> Result<Self> {
        b.check()?;
        if other.contains(&Q::zero()) {
            return Err(Error::DivisionByZero);
        }
        let inv = Self::new(
            Q::one().div(&other.upper, b)?,
            Q::one().div(&other.lower, b)?,
        )?;
        self.mul(&inv, b)
    }

    /// Integer powers on the full box. Even positive powers attain their
    /// minimum at zero if the input crosses zero.
    pub fn pow(&self, exponent: i64, b: &mut Budget) -> Result<Self> {
        b.check()?;
        let zero = self.contains(&Q::zero());
        if zero && exponent <= 0 {
            return Err(Error::DivisionByZero);
        }
        let left = self.lower.pow(exponent, b)?;
        let right = self.upper.pow(exponent, b)?;
        let lower = if zero && exponent % 2 == 0 {
            Q::zero()
        } else {
            (&left).min(&right).clone()
        };
        Self::new(lower, left.max(right))
    }

    /// Principal square root. Each nonexact endpoint is rounded outward
    /// by less than 2^(-bits). The input can itself have positive width.
    pub fn sqrt(&self, bits: u32, b: &mut Budget) -> Result<Self> {
        b.check()?;
        if self.lower.sign().is_lt() {
            return Err(Error::Unsupported(
                "square root requires a nonnegative interval",
            ));
        }
        let left = Self::sqrt_point(&self.lower, bits, b)?;
        if self.lower == self.upper {
            return Ok(left);
        }
        let right = Self::sqrt_point(&self.upper, bits, b)?;
        Self::new(left.lower, right.upper)
    }

    fn sqrt_point(x: &Q, bits: u32, b: &mut Budget) -> Result<Self> {
        if let Some(q) = x.exact_sqrt(b)? {
            return Ok(Self::point(q));
        }
        b.bits((bits as usize).saturating_mul(2).saturating_add(1))?;
        let scale = Q::from(2).pow(i64::from(bits), b)?;
        let scaled = x.mul(&scale.mul(&scale, b)?, b)?;
        let index = scaled.floor_sqrt(b)?;
        let lo = index.div(&scale, b)?;
        let hi = index.add(&Q::one(), b)?.div(&scale, b)?;
        Self::new(lo, hi)
    }
}

impl Poly {
    /// Horner evaluation by inclusion. A box containing zero does not
    /// prove that the polynomial has a root in the argument interval.
    pub fn range(&self, domain: &Enclosure, b: &mut Budget) -> Result<Enclosure> {
        b.check()?;
        self.coefficients()
            .iter()
            .rev()
            .try_fold(Enclosure::point(Q::zero()), |acc, c| {
                let product = acc.mul(domain, b)?;
                Enclosure::new(product.lower.add(c, b)?, product.upper.add(c, b)?)
            })
    }
}
