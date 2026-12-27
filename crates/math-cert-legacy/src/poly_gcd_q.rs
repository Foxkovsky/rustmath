//! Independent Micro-TCB checker for univariate polynomial GCD and LCM over `Q[x]`.
//!
//! Uses explicit cofactor and Bézout identity replay without running Euclid's
//! algorithm in the checker:
//! - GCD(`A`, `B`) = `G`: `G * Q_a = A`, `G * Q_b = B`, `U * Q_a + V * Q_b = 1`
//! - LCM(`A`, `B`) = `L`: `A * C_a = L`, `B * C_b = L`, `U * C_a + V * C_b = 1`

use crate::poly_q::{decode_canonical_witness, poly_add, poly_mul};
use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

/// Verifies a polynomial GCD (`is_gcd = true`) or LCM (`is_gcd = false`) claim over `Q[x]`.
#[allow(clippy::too_many_arguments)]
pub fn check_poly_gcd_lcm_q(
    is_gcd: bool,
    left: &[CertRat],
    right: &[CertRat],
    result: &[CertRat],
    cofactor_a: &[CertRat],
    cofactor_b: &[CertRat],
    bezout_u: &[CertRat],
    bezout_v: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let a = decode_nonzero_poly(left, budget)?;
    let b = decode_nonzero_poly(right, budget)?;
    let r = decode_nonzero_poly(result, budget)?;
    // Canonical positive leading coefficient prevents arbitrary unit ambiguity.
    if r.last().is_none_or(|lc| lc.sign_i8() <= 0) {
        return Err(CertError::NonCanonicalWitness);
    }
    let ca = decode_nonzero_poly(cofactor_a, budget)?;
    let cb = decode_nonzero_poly(cofactor_b, budget)?;
    let u = decode_canonical_witness(bezout_u, budget)?;
    let v = decode_canonical_witness(bezout_v, budget)?;

    if is_gcd {
        if poly_mul(&r, &ca, budget)? != a || poly_mul(&r, &cb, budget)? != b {
            return Err(CertError::ConclusionMismatch);
        }
    } else if poly_mul(&a, &ca, budget)? != r || poly_mul(&b, &cb, budget)? != r {
        return Err(CertError::ConclusionMismatch);
    }

    // Bézout identity U * ca + V * cb == 1 certifies coprimality of cofactors,
    // proving maximality of GCD and minimality of LCM without solver search.
    let uca = poly_mul(&u, &ca, budget)?;
    let vcb = poly_mul(&v, &cb, budget)?;
    let bezout_sum = poly_add(&uca, &vcb, budget.max_int_bits)?;
    if bezout_sum != [ExactRat::one()] {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn decode_nonzero_poly(coeffs: &[CertRat], budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    let poly = decode_canonical_witness(coeffs, budget)?;
    if poly.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    Ok(poly)
}
