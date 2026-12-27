//! Reconstruct displayable symbolic results through the shared expression model.

use crate::{Fraction, Poly, Q, Result};
use math_kernel::{Budget, Builder, Expr, Id, op};

impl Q {
    pub fn to_expr(&self, b: &mut Budget) -> Result<Expr> {
        let mut a = Builder::new()?;
        let id = self.insert(&mut a, b)?;
        Ok(a.freeze(id)?)
    }

    pub(crate) fn insert(&self, a: &mut Builder, b: &mut Budget) -> Result<Id> {
        b.bits(self.bits())?;
        let mut id = a.number(&self.abs().numerator(), b)?;
        if !self.is_integer() {
            let d = a.number(&self.denominator(), b)?;
            id = a.call(op::DIV, &[id, d], b)?;
        }
        if self.sign().is_lt() {
            id = a.call(op::NEG, &[id], b)?;
        }
        Ok(id)
    }
}

impl Poly {
    pub fn to_expr(&self, target: &str, b: &mut Budget) -> Result<Expr> {
        let mut a = Builder::new()?;
        let id = self.insert(&mut a, target, b)?;
        Ok(a.freeze(id)?)
    }
    fn insert(&self, a: &mut Builder, target: &str, b: &mut Budget) -> Result<Id> {
        let mut sum = None;
        for (i, c) in self.coefficients().iter().enumerate().rev() {
            b.work(1)?;
            if c.is_zero() {
                continue;
            }
            let mut term = if i == 0 {
                c.abs().insert(a, b)?
            } else {
                a.user(target, b)?
            };
            if i >= 2 {
                let exponent = a.number(&i.to_string(), b)?;
                term = a.call(op::POW, &[term, exponent], b)?;
            }
            if i > 0 && !c.abs().is_one() {
                let k = c.abs().insert(a, b)?;
                term = a.call(op::MUL, &[k, term], b)?;
            }
            sum = Some(match (sum, c.sign().is_lt()) {
                (None, false) => term,
                (None, true) => a.call(op::NEG, &[term], b)?,
                (Some(prev), true) => a.call(op::SUB, &[prev, term], b)?,
                (Some(prev), false) => a.call(op::ADD, &[prev, term], b)?,
            });
        }
        match sum {
            Some(id) => Ok(id),
            None => Ok(a.number("0", b)?),
        }
    }

    pub fn nonzero_expr(&self, target: &str, b: &mut Budget) -> Result<Expr> {
        let mut a = Builder::new()?;
        let id = self.insert(&mut a, target, b)?;
        let zero = a.number("0", b)?;
        let predicate = a.call(op::NE, &[id, zero], b)?;
        Ok(a.freeze(predicate)?)
    }
}

impl Fraction {
    /// The caller must carry the domain alongside this expression.
    pub fn value_expr(&self, target: &str, b: &mut Budget) -> Result<Expr> {
        let mut a = Builder::new()?;
        let n = self.numerator().insert(&mut a, target, b)?;
        let id = if self.denominator().is_one() {
            n
        } else {
            let d = self.denominator().insert(&mut a, target, b)?;
            a.call(op::DIV, &[n, d], b)?
        };
        Ok(a.freeze(id)?)
    }
    /// Reify a rational value as a strict term. Each reciprocal retains one
    /// original exclusion, even if normalization cancelled its factor.
    pub fn guarded_expr(&self, target: &str, b: &mut Budget) -> Result<Expr> {
        let value = self.value_expr(target, b)?;
        let count = self.guards().count();
        if count == 0 {
            return Ok(value);
        }
        b.reserve(count.saturating_add(1).saturating_mul(size_of::<Id>()))?;
        let mut a = Builder::new()?;
        let mut args = Vec::with_capacity(count + 1);
        args.push(a.import(&value, b)?);
        let one = a.number("1", b)?;
        for p in self.guards() {
            let denominator = p.insert(&mut a, target, b)?;
            args.push(a.call(op::DIV, &[one, denominator], b)?);
        }
        let root = a.call(op::REQUIRE, &args, b)?;
        Ok(a.freeze(root)?)
    }

    pub fn restrictions(&self, target: &str, b: &mut Budget) -> Result<Vec<Expr>> {
        self.guards().map(|p| p.nonzero_expr(target, b)).collect()
    }
}
