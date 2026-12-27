//! Independent Micro-TCB checker for rational conic section classification and centering.
//!
//! Mirrors `formal/lean/ConicSectionCert.lean`:
//! - Exact discriminant `Delta = b^2 - 4*a*c` determines ellipse/circle (`< 0`),
//!   parabola (`= 0`), or hyperbola (`> 0`).
//! - Center `(h, k)` satisfies `Delta != 0` and exact gradient stationarity
//!   `2*a*h + b*k + d = 0` and `b*h + 2*c*k + e = 0`.

use crate::rat::CertRat;
use crate::schema_types::{ConicCoeffs, ConicFamily};
use crate::{Budget, CertError};

/// Verifies conic family classification and optional exact center `(h, k)` over `Q`.
pub fn check_conic_q(
    coeffs: &ConicCoeffs,
    claimed_family: ConicFamily,
    claimed_center: Option<(&CertRat, &CertRat)>,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let a = coeffs.a.to_exact(bits)?;
    let b = coeffs.b.to_exact(bits)?;
    let c = coeffs.c.to_exact(bits)?;
    let d = coeffs.d.to_exact(bits)?;
    let e = coeffs.e.to_exact(bits)?;
    let _f = coeffs.f.to_exact(bits)?;

    if a.is_zero() && b.is_zero() && c.is_zero() {
        return Err(CertError::NonCanonicalWitness);
    }

    let four = CertRat::from_int(4).to_exact(bits)?;
    let b_sq = b.checked_mul(&b, bits)?;
    let ac = a.checked_mul(&c, bits)?;
    let four_ac = four.checked_mul(&ac, bits)?;
    let disc = b_sq.checked_sub(&four_ac, bits)?;

    let sign = disc.sign_i8();
    let family_ok = match claimed_family {
        ConicFamily::EllipseOrCircle => sign < 0,
        ConicFamily::Parabola => sign == 0,
        ConicFamily::Hyperbola => sign > 0,
    };
    if !family_ok {
        return Err(CertError::ConclusionMismatch);
    }

    if let Some((h_rat, k_rat)) = claimed_center {
        if disc.is_zero() {
            return Err(CertError::ConclusionMismatch);
        }
        let h = h_rat.to_exact(bits)?;
        let k = k_rat.to_exact(bits)?;
        let two = CertRat::from_int(2).to_exact(bits)?;
        // grad_x = 2*a*h + b*k + d = 0
        let ah = a.checked_mul(&h, bits)?;
        let two_ah = two.checked_mul(&ah, bits)?;
        let bk = b.checked_mul(&k, bits)?;
        let gx = two_ah.checked_add(&bk, bits)?.checked_add(&d, bits)?;
        // grad_y = b*h + 2*c*k + e = 0
        let bh = b.checked_mul(&h, bits)?;
        let ck = c.checked_mul(&k, bits)?;
        let two_ck = two.checked_mul(&ck, bits)?;
        let gy = bh.checked_add(&two_ck, bits)?.checked_add(&e, bits)?;
        if !gx.is_zero() || !gy.is_zero() {
            return Err(CertError::ConclusionMismatch);
        }
    }

    Ok(())
}
