//! Independent Micro-TCB checker for univariate polynomial degree and
//! Euclidean remainder over `Q[x]`.
//!
//! - Degree(`P`) = `d`: `P` is a canonical nonzero polynomial with `deg(P) = d`
//!   (no trailing zero coefficient, `len(P) = d + 1`).
//! - Remainder(`A`, `B`) = `R`: explicit quotient `Q` satisfies
//!   `A == B * Q + R` with `B != 0` and either `R == 0` or `deg(R) < deg(B)`.

use crate::poly_q::{decode_canonical_witness, poly_add, poly_mul};
use crate::rat::CertRat;
use crate::{Budget, CertError};

/// Verifies a univariate polynomial degree claim `deg(poly) = degree`.
pub fn check_poly_deg_q(poly: &[CertRat], degree: u32, budget: &Budget) -> Result<(), CertError> {
    let decoded = decode_canonical_witness(poly, budget)?;
    if decoded.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let actual =
        u32::try_from(decoded.len() - 1).map_err(|_| CertError::BudgetExceeded("degree"))?;
    if actual != degree {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies a univariate polynomial remainder claim `rem(dividend, divisor) = remainder`
/// using explicit quotient witness `quotient`.
pub fn check_poly_rem_q(
    dividend: &[CertRat],
    divisor: &[CertRat],
    remainder: &[CertRat],
    quotient: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let a = decode_canonical_witness(dividend, budget)?;
    let b = decode_canonical_witness(divisor, budget)?;
    let r = decode_canonical_witness(remainder, budget)?;
    let q = decode_canonical_witness(quotient, budget)?;
    if b.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    // Canonical remainder bound: R == 0 or deg(R) < deg(B).
    if !r.is_empty() && r.len() >= b.len() {
        return Err(CertError::ConclusionMismatch);
    }
    let bq = poly_mul(&b, &q, budget)?;
    let recon = poly_add(&bq, &r, budget.max_int_bits)?;
    if recon != a {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
