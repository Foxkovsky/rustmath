//! Trusted exact polynomial primitives shared by solvers and verifiers.
//!
//! [`unipoly`] holds dense univariate polynomials over `Rat`; [`multivar`]
//! holds sparse multivariate polynomials keyed by [`Monomial`]. Both enforce
//! small structural budgets so untrusted input cannot exhaust memory.

pub(crate) mod algebra_bridge;
pub(crate) mod algebra_order;
pub(crate) mod bivariate;
pub(crate) mod elementary;
pub(crate) mod exponential;
pub mod factor;
mod factor_split;
pub(crate) mod linear_reduction;
pub mod mfactor;
pub mod mgcd;
pub mod multivar;
pub(crate) mod parameter;
pub(crate) mod planar;
pub(crate) mod quadratic_fiber;
pub(crate) mod radical;
pub mod rational;
pub(crate) mod sign_product;
pub(crate) mod sturm;
pub(crate) mod surd_poly;
pub mod sym_exp;
mod sym_exp_parse;
pub mod unipoly;

pub use multivar::{Monomial, MultiPoly};
pub use unipoly::{MAX_POLY_DEGREE, UniPoly};

use crate::ast::{SymbolId, Unsupported};
use crate::canon::eval::to_unsupported;
use crate::num::{Int, Rat};

impl UniPoly {
    /// Dense coefficients in one named variable. Reject any other symbol
    /// before dropping the monomials, including in a constant coefficient.
    pub(crate) fn from_sparse(p: &MultiPoly, var: &SymbolId) -> Result<Self, Unsupported> {
        let degree = p.degree_in(var) as usize;
        if degree > MAX_POLY_DEGREE {
            return Err(Unsupported::OutOfScope("poly_degree_budget"));
        }
        let mut coeffs = vec![Rat::zero(); degree + 1];
        for (m, c) in p.terms() {
            if m.keys().any(|v| v != var) {
                return Err(Unsupported::OutOfScope("not_univariate"));
            }
            let e = m.get(var).copied().unwrap_or(0) as usize;
            coeffs[e] = c.clone();
        }
        Self::from_coeffs(coeffs)
    }
}

/// Returns the least common multiple of two non-negative integers.
pub(crate) fn lcm(left: &Int, right: &Int) -> Result<Int, Unsupported> {
    if right.is_zero() {
        return Ok(left.clone());
    }
    let gcd = left.gcd(right);
    let reduced = left
        .checked_div_exact(&gcd)
        .map_err(to_unsupported)?
        .ok_or(Unsupported::OutOfScope("integer_gcd_failure"))?;
    reduced.checked_mul(right).map_err(to_unsupported)
}
