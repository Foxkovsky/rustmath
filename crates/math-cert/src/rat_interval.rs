//! Certified exact rational interval arithmetic (`v5.3.0`).
//!
//! Mirrors the machine-checked enclosure theorems in `formal/lean/RatIntervalCert.lean`:
//! every operation enforces explicit `Budget` bit limits and fails closed on inverted bounds
//! or division by an interval containing zero.

use core::cmp::Ordering;

use crate::rat::ExactRat;
use crate::{Budget, CertError};

/// Closed exact rational interval `[lo, hi]` with invariant `lo <= hi`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedRatInterval {
    lo: ExactRat,
    hi: ExactRat,
}

impl ClosedRatInterval {
    /// Constructs `[lo, hi]`, failing closed if `lo > hi`.
    pub fn new(lo: ExactRat, hi: ExactRat) -> Result<Self, CertError> {
        if lo.cmp_exact(&hi) == Ordering::Greater {
            return Err(CertError::MalformedEnvelope("inverted_interval_bounds"));
        }
        Ok(Self { lo, hi })
    }

    /// Constructs the degenerate point interval `[x, x]`.
    #[must_use]
    pub fn point(x: ExactRat) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    /// Lower endpoint `lo`.
    #[must_use]
    pub fn lo(&self) -> &ExactRat {
        &self.lo
    }

    /// Upper endpoint `hi`.
    #[must_use]
    pub fn hi(&self) -> &ExactRat {
        &self.hi
    }

    /// Returns `true` iff `self.lo <= x <= self.hi`.
    #[must_use]
    pub fn contains(&self, x: &ExactRat) -> bool {
        self.lo.cmp_exact(x) != Ordering::Greater && x.cmp_exact(&self.hi) != Ordering::Greater
    }

    /// Returns `true` iff `0` lies strictly outside `[lo, hi]` (`lo > 0` or `hi < 0`).
    #[must_use]
    pub fn is_disjoint_from_zero(&self) -> bool {
        self.lo.sign_i8() > 0 || self.hi.sign_i8() < 0
    }

    /// Exact enclosure for `x + y` (`x in self, y in rhs`).
    pub fn checked_add(&self, rhs: &Self, budget: &Budget) -> Result<Self, CertError> {
        Ok(Self {
            lo: self.lo.checked_add(&rhs.lo, budget.max_int_bits)?,
            hi: self.hi.checked_add(&rhs.hi, budget.max_int_bits)?,
        })
    }

    /// Exact enclosure for `-x` (`x in self`).
    #[must_use]
    pub fn neg(&self) -> Self {
        Self {
            lo: self.hi.neg(),
            hi: self.lo.neg(),
        }
    }

    /// Exact enclosure for `x - y` (`x in self, y in rhs`).
    pub fn checked_sub(&self, rhs: &Self, budget: &Budget) -> Result<Self, CertError> {
        self.checked_add(&rhs.neg(), budget)
    }

    /// Exact enclosure for `x * y` via the minimum and maximum of the four corner products.
    pub fn checked_mul(&self, rhs: &Self, budget: &Budget) -> Result<Self, CertError> {
        let bits = budget.max_int_bits;
        let p1 = self.lo.checked_mul(&rhs.lo, bits)?;
        let p2 = self.lo.checked_mul(&rhs.hi, bits)?;
        let p3 = self.hi.checked_mul(&rhs.lo, bits)?;
        let p4 = self.hi.checked_mul(&rhs.hi, bits)?;
        let lo = rat_min(
            rat_min(p1.clone(), p2.clone()),
            rat_min(p3.clone(), p4.clone()),
        );
        let hi = rat_max(rat_max(p1, p2), rat_max(p3, p4));
        Ok(Self { lo, hi })
    }

    /// Exact enclosure for `x / y`, refusing any divisor interval containing `0`.
    pub fn checked_div(&self, rhs: &Self, budget: &Budget) -> Result<Self, CertError> {
        if !rhs.is_disjoint_from_zero() {
            return Err(CertError::MalformedEnvelope(
                "interval_divisor_contains_zero",
            ));
        }
        let bits = budget.max_int_bits;
        let inv_lo = ExactRat::one().checked_div(&rhs.hi, bits)?;
        let inv_hi = ExactRat::one().checked_div(&rhs.lo, bits)?;
        let inv = Self::new(inv_lo, inv_hi)?;
        self.checked_mul(&inv, budget)
    }

    /// Tight exact enclosure for `x^exp` (`exp <= budget.max_exponent`).
    pub fn checked_pow(&self, exp: u32, budget: &Budget) -> Result<Self, CertError> {
        if exp > budget.max_exponent {
            return Err(CertError::BudgetExceeded("interval_exponent"));
        }
        if exp == 0 {
            return Ok(Self::point(ExactRat::one()));
        }
        let a = exact_pow(&self.lo, exp, budget.max_int_bits)?;
        let b = exact_pow(&self.hi, exp, budget.max_int_bits)?;
        if exp % 2 == 1 {
            return Ok(Self { lo: a, hi: b });
        }
        let hi = rat_max(a.clone(), b.clone());
        let lo = if self.lo.sign_i8() <= 0 && self.hi.sign_i8() >= 0 {
            ExactRat::zero()
        } else {
            rat_min(a, b)
        };
        Ok(Self { lo, hi })
    }

    /// Sound Horner enclosure of ascending polynomial `coeffs` over `self`.
    pub fn eval_poly_horner(
        coeffs: &[ExactRat],
        x: &Self,
        budget: &Budget,
    ) -> Result<Self, CertError> {
        if coeffs.len() > budget.max_degree.saturating_add(1) {
            return Err(CertError::BudgetExceeded("poly_degree"));
        }
        let mut acc = Self::point(ExactRat::zero());
        for coeff in coeffs.iter().rev() {
            let scaled = acc.checked_mul(x, budget)?;
            acc = scaled.checked_add(&Self::point(coeff.clone()), budget)?;
        }
        Ok(acc)
    }

    /// Certifies a single monotone isolating box `[lo, hi]` for `poly` (`lo < hi`,
    /// `poly(lo) * poly(hi) < 0`, and `0 ∉ poly'([lo, hi])`), mirroring `SturmRootCert.lean`.
    pub fn check_root_isolation_box(
        poly: &[ExactRat],
        box_iv: &Self,
        budget: &Budget,
    ) -> Result<(), CertError> {
        if box_iv.lo.cmp_exact(&box_iv.hi) != Ordering::Less {
            return Err(CertError::ConclusionMismatch);
        }
        let v_lo = eval_poly_exact(poly, &box_iv.lo, budget)?;
        let v_hi = eval_poly_exact(poly, &box_iv.hi, budget)?;
        if i16::from(v_lo.sign_i8()) * i16::from(v_hi.sign_i8()) >= 0 {
            return Err(CertError::ConclusionMismatch);
        }
        let deriv = poly_deriv_exact(poly, budget)?;
        let deriv_encl = Self::eval_poly_horner(&deriv, box_iv, budget)?;
        if !deriv_encl.is_disjoint_from_zero() {
            return Err(CertError::ConclusionMismatch);
        }
        Ok(())
    }

    /// Certifies a strictly ordered pairwise-disjoint list of monotone root-isolating boxes.
    pub fn check_root_isolation_list(
        poly: &[ExactRat],
        boxes: &[Self],
        budget: &Budget,
    ) -> Result<(), CertError> {
        for pair in boxes.windows(2) {
            if pair[0].hi.cmp_exact(&pair[1].lo) != Ordering::Less {
                return Err(CertError::ConclusionMismatch);
            }
        }
        for box_iv in boxes {
            Self::check_root_isolation_box(poly, box_iv, budget)?;
        }
        Ok(())
    }
}

fn eval_poly_exact(
    coeffs: &[ExactRat],
    x: &ExactRat,
    budget: &Budget,
) -> Result<ExactRat, CertError> {
    if coeffs.len() > budget.max_degree.saturating_add(1) {
        return Err(CertError::BudgetExceeded("poly_degree"));
    }
    let mut acc = ExactRat::zero();
    for c in coeffs.iter().rev() {
        acc = acc
            .checked_mul(x, budget.max_int_bits)?
            .checked_add(c, budget.max_int_bits)?;
    }
    Ok(acc)
}

fn poly_deriv_exact(coeffs: &[ExactRat], budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    let mut out = Vec::with_capacity(coeffs.len().saturating_sub(1));
    for (idx, c) in coeffs.iter().enumerate().skip(1) {
        let k = i64::try_from(idx).map_err(|_| CertError::BudgetExceeded("poly_degree"))?;
        let k_rat = crate::rat::CertRat::from_int(k).to_exact(budget.max_int_bits)?;
        out.push(c.checked_mul(&k_rat, budget.max_int_bits)?);
    }
    while out.last().is_some_and(ExactRat::is_zero) {
        out.pop();
    }
    Ok(out)
}

fn exact_pow(base: &ExactRat, exp: u32, max_bits: u64) -> Result<ExactRat, CertError> {
    let mut result = ExactRat::one();
    let mut factor = base.clone();
    let mut rem = exp;
    while rem > 0 {
        if rem & 1 == 1 {
            result = result.checked_mul(&factor, max_bits)?;
        }
        rem >>= 1;
        if rem > 0 {
            factor = factor.checked_mul(&factor, max_bits)?;
        }
    }
    Ok(result)
}

fn rat_min(a: ExactRat, b: ExactRat) -> ExactRat {
    if a.cmp_exact(&b) != Ordering::Greater {
        a
    } else {
        b
    }
}

fn rat_max(a: ExactRat, b: ExactRat) -> ExactRat {
    if a.cmp_exact(&b) != Ordering::Less {
        a
    } else {
        b
    }
}
