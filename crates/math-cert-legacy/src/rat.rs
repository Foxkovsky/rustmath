//! Canonical rational input for historical certificate formats.

use crate::CertError;
pub use math_cert::ExactRat;
use serde::{Deserialize, Serialize};

/// Exact reduced rational wire form `num / den` (`den > 0`, `gcd(|num|, den) == 1`, zero = `0/1`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertRat {
    /// Exact decimal integer numerator.
    pub num: i64,
    /// Exact positive decimal integer denominator.
    pub den: i64,
}

impl CertRat {
    /// Constructs a canonical rational from small integers (caller validates or uses `from_int`).
    #[must_use]
    pub const fn new(num: i64, den: i64) -> Self {
        Self { num, den }
    }

    /// Constructs a canonical integer rational `n / 1`.
    #[must_use]
    pub const fn from_int(num: i64) -> Self {
        Self { num, den: 1 }
    }

    /// Validates canonical representation and converts into a bounded exact `ExactRat`.
    ///
    /// # Errors
    ///
    /// Returns [`CertError::NonCanonicalRational`] if `den <= 0`, `num == 0 && den != 1`,
    /// or `gcd(|num|, den) != 1`, or [`CertError::BudgetExceeded`] if bit limits are exceeded.
    pub fn to_exact(&self, max_bits: u64) -> Result<ExactRat, CertError> {
        ExactRat::from_pair(self.num, self.den, max_bits)
    }
}
