//! Interpolate over Q(x) on the grid y=0,1,...,n. Clear only the
//! denominators and preserve every inherited exclusion separately.
use crate::{Binary, Budget, Error, Fraction, LinearFactor, Poly, Q, Result, split_graphs};
use math_kernel::Resource;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphProduct<T = Fraction> {
    /// Scalar or rational function of the original parameter x.
    pub coefficient: T,
    /// Factors A(x)y − B(x).
    pub factors: Vec<LinearFactor>,
    /// Factors P(y)x − Q(y) of degree at least two in y.
    pub reverse: Vec<LinearFactor>,
}

/// Recover a candidate graph product from values at successive integers.
/// The caller has to establish a polynomial degree bound and a common
/// domain in the source expression. The samples alone cannot prove these.
pub fn split_samples(values: &[Fraction], b: &mut Budget) -> Result<Option<GraphProduct>> {
    if values.is_empty() {
        return Err(Error::Unsupported("missing interpolation samples"));
    }
    let (mut f, denominator) = crate::rational::clear_denominators(values, b)?;
    interpolate_consecutive(&mut f, b)?;
    let Some(split) = split_graphs(&f, b)? else {
        return Ok(None);
    };
    let mut coefficient = Fraction::polynomial(split.coefficient).combine(
        Binary::Divide,
        &Fraction::polynomial(denominator),
        b,
    )?;
    for v in values {
        coefficient.require(v, b)?;
    }
    Ok(Some(GraphProduct {
        coefficient,
        factors: split.factors,
        reverse: split.reverse,
    }))
}

/// Replace values at y = 0,1,...,n by coefficients in ascending
/// powers of y. Callers must justify the degree bound separately.
/// First compute Newton divided differences in-place. Then expand the
/// nested basis (y-k) from the innermost term back to the constant.
pub fn interpolate_consecutive(a: &mut [Poly], b: &mut Budget) -> Result<()> {
    for k in 1..a.len() {
        let scale = Q::ratio(1, i64::try_from(k).map_err(|_| Resource::Operations)?)?;
        for i in (k..a.len()).rev() {
            b.work(1)?;
            a[i] = a[i].sub(&a[i - 1], b)?.scale(&scale, b)?;
        }
    }
    for k in (1..a.len()).rev() {
        let scale = Q::from(i64::try_from(k).map_err(|_| Resource::Operations)?);
        for i in k..a.len() - 1 {
            b.work(1)?;
            a[i] = a[i].sub(&a[i + 1].scale(&scale, b)?, b)?;
        }
    }
    Ok(())
}
