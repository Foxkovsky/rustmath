//! Canonical arbitrary-precision rationals for exact proof replay.

use core::str::FromStr;

use malachite_base::num::arithmetic::traits::{Gcd, Sign, UnsignedAbs};
use malachite_base::num::basic::traits::{One, Zero};
use malachite_base::num::logic::traits::SignificantBits;
use malachite_nz::integer::Integer;
use malachite_nz::natural::Natural;

use crate::CertError;

/// Internal canonical exact rational over arbitrary-precision `malachite` integers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactRat {
    num: Integer,
    den: Natural,
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.cmp_exact(other)
    }
}

impl ExactRat {
    /// Returns `0 / 1`.
    #[must_use]
    pub fn zero() -> Self {
        Self {
            num: Integer::ZERO,
            den: Natural::ONE,
        }
    }

    /// Returns `1 / 1`.
    #[must_use]
    pub fn one() -> Self {
        Self {
            num: Integer::ONE,
            den: Natural::ONE,
        }
    }

    /// Returns true iff the rational equals zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.num == Integer::ZERO
    }

    /// Returns `-1`, `0`, or `1` according to the sign of this rational.
    #[must_use]
    pub fn sign_i8(&self) -> i8 {
        match self.num.sign() {
            core::cmp::Ordering::Less => -1,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 1,
        }
    }

    /// Exact mathematical comparison `self <=> rhs` in `Q`.
    #[must_use]
    pub fn cmp_exact(&self, rhs: &Self) -> core::cmp::Ordering {
        let lhs_cross = &self.num * Integer::from(&rhs.den);
        let rhs_cross = &rhs.num * Integer::from(&self.den);
        lhs_cross.cmp(&rhs_cross)
    }

    pub(crate) fn exponent(&self) -> Result<(i64, u32), CertError> {
        let over = |_| CertError::BudgetExceeded("exponent");
        let p = u32::try_from(self.num.unsigned_abs_ref()).map_err(over)?;
        let q = u32::try_from(&self.den).map_err(over)?;
        Ok((i64::from(p) * i64::from(self.sign_i8()), q))
    }

    /// Reconstruct and check a root of the magnitude on each coprime
    /// integer. The recomposed powers are bounded by the input width.
    pub(crate) fn root_magnitude(&self, n: u32) -> Option<Self> {
        use malachite_base::num::arithmetic::traits::{FloorRoot, Pow};
        fn exact(z: &Natural, n: u64) -> Option<Natural> {
            if z.significant_bits() <= 1 {
                return Some(z.clone());
            }
            if n >= z.significant_bits() {
                return None;
            }
            let r = z.floor_root(n);
            ((&r).pow(n) == *z).then_some(r)
        }
        if n == 0 {
            return None;
        }
        let n = u64::from(n);
        Some(Self {
            num: Integer::from(exact(self.num.unsigned_abs_ref(), n)?),
            den: exact(&self.den, n)?,
        })
    }

    pub(crate) fn width(&self) -> u64 {
        self.num.significant_bits().max(self.den.significant_bits())
    }

    /// Checks that numerator and denominator stay within the bit budget.
    pub fn check_bits(&self, max_bits: u64) -> Result<(), CertError> {
        if self.width() > max_bits {
            return Err(CertError::BudgetExceeded("rational_bits"));
        }
        Ok(())
    }

    /// Canonical reduction enforcing `den > 0`, `gcd(|num|, den) == 1`, zero = `0/1`.
    fn reduced(num: Integer, den: Natural, max_bits: u64) -> Result<Self, CertError> {
        if den == Natural::ZERO {
            return Err(CertError::NonCanonicalRational);
        }
        if num == Integer::ZERO {
            return Ok(Self::zero());
        }
        let g = (&num).unsigned_abs().gcd(&den);
        let g_int = Integer::from(&g);
        let r_num = num / g_int;
        let r_den = den / g;
        let out = Self {
            num: r_num,
            den: r_den,
        };
        out.check_bits(max_bits)?;
        Ok(out)
    }

    /// Exact addition `self + rhs` under `max_bits`.
    pub fn checked_add(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let num = &self.num * Integer::from(&rhs.den) + &rhs.num * Integer::from(&self.den);
        let den = &self.den * &rhs.den;
        Self::reduced(num, den, max_bits)
    }

    /// Exact subtraction `self - rhs` under `max_bits`.
    pub fn checked_sub(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let num = &self.num * Integer::from(&rhs.den) - &rhs.num * Integer::from(&self.den);
        let den = &self.den * &rhs.den;
        Self::reduced(num, den, max_bits)
    }

    /// Exact multiplication `self * rhs` under `max_bits`.
    pub fn checked_mul(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let num = &self.num * &rhs.num;
        let den = &self.den * &rhs.den;
        Self::reduced(num, den, max_bits)
    }

    /// Exact division `self / rhs` (`rhs != 0`) under `max_bits`.
    pub fn checked_div(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        if rhs.num == Integer::ZERO {
            return Err(CertError::NonCanonicalRational);
        }
        let mut num = &self.num * Integer::from(&rhs.den);
        if rhs.num < Integer::ZERO {
            num = -num;
        }
        let den = &self.den * (&rhs.num).unsigned_abs();
        Self::reduced(num, den, max_bits)
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            num: -&self.num,
            den: self.den.clone(),
        }
    }

    /// Exact absolute value `|self|`.
    #[must_use]
    pub fn abs(&self) -> Self {
        if self.sign_i8() < 0 {
            self.neg()
        } else {
            self.clone()
        }
    }

    /// Exact nonnegative integer power `self^exp` via binary exponentiation under `max_bits`.
    pub fn checked_pow(&self, mut exp: u32, max_bits: u64) -> Result<Self, CertError> {
        let mut acc = Self::one();
        let mut factor = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.checked_mul(&factor, max_bits)?;
            }
            exp >>= 1;
            if exp > 0 {
                factor = factor.checked_mul(&factor, max_bits)?;
            }
        }
        Ok(acc)
    }

    /// Canonical evidence encoding for arbitrary-precision coefficients.
    pub fn canonical(&self) -> String {
        if self.den == Natural::ONE {
            self.num.to_string()
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }

    /// Parses a decimal string rational `"num/den"` if needed in diagnostics/tests.
    pub fn from_decimal_pair(
        num_str: &str,
        den_str: &str,
        max_bits: u64,
    ) -> Result<Self, CertError> {
        let num = Integer::from_str(num_str).map_err(|_| CertError::NonCanonicalRational)?;
        let den_int = Integer::from_str(den_str).map_err(|_| CertError::NonCanonicalRational)?;
        Self::canonical_pair(num, den_int, max_bits)
    }

    /// Reject a non-reduced pair instead of normalizing a wire value.
    pub fn from_pair(num: i64, den: i64, max_bits: u64) -> Result<Self, CertError> {
        Self::canonical_pair(Integer::from(num), Integer::from(den), max_bits)
    }

    fn canonical_pair(num: Integer, den_int: Integer, max_bits: u64) -> Result<Self, CertError> {
        if den_int <= Integer::ZERO {
            return Err(CertError::NonCanonicalRational);
        }
        let den = den_int.unsigned_abs();
        if num == Integer::ZERO {
            return if den == Natural::ONE {
                Ok(Self::zero())
            } else {
                Err(CertError::NonCanonicalRational)
            };
        }
        if (&num).unsigned_abs().gcd(&den) != Natural::ONE {
            return Err(CertError::NonCanonicalRational);
        }
        let out = Self { num, den };
        out.check_bits(max_bits)?;
        Ok(out)
    }

    pub(crate) fn checked_pow_i64(&self, exp: i64, max_bits: u64) -> Result<Self, CertError> {
        let mag =
            u32::try_from(exp.unsigned_abs()).map_err(|_| CertError::BudgetExceeded("exponent"))?;
        let p = self.checked_pow(mag, max_bits)?;
        if exp < 0 {
            Self::one().checked_div(&p, max_bits)
        } else {
            Ok(p)
        }
    }

    /// Primitive integer leading coefficient `L >= 1` after clearing denominators
    /// of `poly`; every rational root of `poly` has the form `k / L` (`k in Z`).
    pub(crate) fn integer_lead_scale(poly: &[Self], max_bits: u64) -> Result<Natural, CertError> {
        use malachite_base::num::arithmetic::traits::Lcm;
        if poly.len() < 2 {
            return Ok(Natural::ONE);
        }
        let mut lcm = Natural::ONE;
        for c in poly {
            lcm = lcm.lcm(&c.den);
            if lcm.significant_bits() > max_bits {
                return Err(CertError::BudgetExceeded("rational_bits"));
            }
        }
        let mut content = Natural::ZERO;
        let mut lead = Natural::ZERO;
        for (idx, c) in poly.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let scaled = c.num.unsigned_abs_ref() * (&lcm / &c.den);
            if scaled.significant_bits() > max_bits {
                return Err(CertError::BudgetExceeded("rational_bits"));
            }
            if idx + 1 == poly.len() {
                lead = scaled.clone();
            }
            content = if content == Natural::ZERO {
                scaled
            } else {
                content.gcd(scaled)
            };
        }
        if content > Natural::ONE {
            lead /= &content;
        }
        Ok(if lead == Natural::ZERO {
            Natural::ONE
        } else {
            lead
        })
    }

    /// Strict interior integer bounds `(k_min, k_max)` for grid points `k / scale` in `(lo, hi)`.
    pub(crate) fn strict_grid_bounds(lo: &Self, hi: &Self, scale: &Natural) -> (Integer, Integer) {
        use malachite_base::num::arithmetic::traits::{CeilingDivMod, DivMod};
        let s = Integer::from(scale);
        let k_min = (&lo.num * &s).div_mod(Integer::from(&lo.den)).0 + Integer::ONE;
        let k_max = (&hi.num * &s).ceiling_div_mod(Integer::from(&hi.den)).0 - Integer::ONE;
        (k_min, k_max)
    }

    pub(crate) fn from_grid_point(
        k: &Integer,
        scale: &Natural,
        max_bits: u64,
    ) -> Result<Self, CertError> {
        if *k == Integer::ZERO {
            return Ok(Self::zero());
        }
        let g = k.unsigned_abs_ref().gcd(scale);
        let num = k / Integer::from(&g);
        let den = scale / g;
        let out = Self { num, den };
        out.check_bits(max_bits)?;
        Ok(out)
    }
}
