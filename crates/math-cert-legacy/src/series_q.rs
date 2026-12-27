//! Independent Micro-TCB infinite geometric series checker (`sum_{k=0}^inf a * r^k = S`).
//!
//! Mirrors `formal/lean/GeoSeriesCert.lean`, where acceptance proves:
//! 1. Exact telescoping partial-sum identity `S_n * (1 - r) = a * (1 - r^n)` for every `n`,
//! 2. Exact residual `(S - S_n) * (1 - r) = a * r^n`,
//! 3. Constructive ε-N convergence `|r| < 1 => ∀ M, ∃ N, ∀ n ≥ N, M * |r.num|^n < r.den^n`.

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

/// Verifies that the infinite geometric series `sum_{k=0}^inf first_term * ratio^k`
/// converges strictly (`|ratio| < 1`) to `claimed_sum` over `Q`.
pub fn check_geo_series_q(
    first_term: &CertRat,
    ratio: &CertRat,
    claimed_sum: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    let max_bits = budget.max_int_bits;
    let a = first_term.to_exact(max_bits)?;
    let r = ratio.to_exact(max_bits)?;
    let sum = claimed_sum.to_exact(max_bits)?;

    // Strict contraction condition |r| < 1 (den > 0 was already enforced by `to_exact`).
    if ratio.num.unsigned_abs() >= ratio.den.unsigned_abs() {
        return Err(CertError::NonCanonicalWitness);
    }

    let one_minus_r = ExactRat::one().checked_sub(&r, max_bits)?;
    let lhs = sum.checked_mul(&one_minus_r, max_bits)?;
    if lhs != a {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
