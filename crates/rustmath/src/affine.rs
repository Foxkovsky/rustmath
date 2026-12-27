//! Exact affine data for consumers that need operands rather than just the
//! solution set. A polynomial with any excluded point is outside this route.

use crate::{Budget, Error, Expr, Rational, Result, Session, compose, latex};
use math_algebra::Poly;
use math_kernel::op;
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Affine {
    pub slope: Rational,
    pub intercept: Rational,
}

impl Affine {
    pub fn constant(value: Rational) -> Self {
        Self {
            slope: Rational::zero(),
            intercept: value,
        }
    }
    pub fn at(&self, x: &Rational, b: &mut Budget) -> Result<Rational> {
        Ok(self.slope.mul(x, b)?.add(&self.intercept, b)?)
    }
    pub fn difference(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            slope: self.slope.sub(&rhs.slope, b)?,
            intercept: self.intercept.sub(&rhs.intercept, b)?,
        })
    }
    fn read(x: &Expr, name: &str, b: &mut Budget) -> Result<Option<Self>> {
        let f = match math_algebra::reduce(x, name, b) {
            Ok(f) => f,
            Err(math_algebra::Error::Unsupported(_)) => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        if f.guards().next().is_some()
            || !f.denominator().is_one()
            || f.numerator().degree().is_some_and(|d| d > 1)
        {
            return Ok(None);
        }
        Ok(Some(Self {
            slope: f.numerator().coefficient(1),
            intercept: f.numerator().coefficient(0),
        }))
    }
}

/// A decomposition of the two operands. Extraction is a search operation.
/// Use independent checks before presenting any derived proposition.
#[derive(Clone, Debug)]
pub struct AffineEquation {
    pub source: String,
    pub variable: String,
    pub left: Affine,
    pub right: Affine,
    name: Arc<str>,
}

impl AffineEquation {
    fn expression(&self, line: &Affine, b: &mut Budget) -> Result<Expr> {
        let p = Poly::from_coefficients(vec![line.intercept.clone(), line.slope.clone()]);
        Ok(p.to_expr(&self.name, b)?)
    }
    pub fn term(&self, line: &Affine, b: &mut Budget) -> Result<String> {
        Ok(latex(&self.expression(line, b)?, b)?)
    }
    pub fn equation(&self, left: &Affine, right: &Affine, b: &mut Budget) -> Result<String> {
        let a = self.expression(left, b)?;
        let d = self.expression(right, b)?;
        let eq = compose::call(op::EQ, &[&a, &d], b)?;
        Ok(latex(&eq, b)?)
    }
}

impl Session {
    /// Recognize a single equality of total affine expressions over Q.
    /// The solution variable is real. Constant-only input has no such target.
    pub fn affine_equation(&self, source: &str, b: &mut Budget) -> Result<Option<AffineEquation>> {
        let original = self.parse(source, b)?;
        let Some((op::EQ, left, right)) = compose::relation(&original)? else {
            return Ok(None);
        };
        let names = original.names(b)?;
        if names.len() != 1 {
            return Ok(None);
        }
        let name = names
            .into_iter()
            .next()
            .ok_or(Error::Invariant("missing free name"))?;
        if self.variable().is_some_and(|x| x != name.as_ref()) {
            return Ok(None);
        }
        let Some(left) = Affine::read(&left, &name, b)? else {
            return Ok(None);
        };
        let Some(right) = Affine::read(&right, &name, b)? else {
            return Ok(None);
        };
        Ok(Some(AffineEquation {
            source: latex(&original, b)?,
            variable: Self::target_latex(&name, b)?,
            left,
            right,
            name,
        }))
    }
}
