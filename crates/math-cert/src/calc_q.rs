//! Independent Micro-TCB checkers for univariate polynomial calculus over `Q`:
//! - Route #8 (`PolyDerivQ`): exact `n`-th formal derivative `d^n/dx^n P(x) = Q(x)`.
//! - Route #9 (`PolyIntegralQ`): polynomial antiderivatives `F'(x) = P(x)` and
//!   definite integrals via the Fundamental Theorem of Calculus `F(b) - F(a) = V`.

use crate::poly_q::{decode_canonical_witness, normalize_poly_q};
use crate::rat::{CertRat, ExactRat};
use crate::schema::CertExpr;
use crate::{Budget, CertError};

/// Computes the trimmed formal derivative `d/dx` of a polynomial coefficient vector.
fn poly_deriv_once(coeffs: &[ExactRat], max_bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if coeffs.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(coeffs.len() - 1);
    for (idx, c) in coeffs.iter().enumerate().skip(1) {
        let idx_i64 =
            i64::try_from(idx).map_err(|_| CertError::BudgetExceeded("polynomial_degree"))?;
        let k = CertRat::from_int(idx_i64).to_exact(max_bits)?;
        out.push(c.checked_mul(&k, max_bits)?);
    }
    while out.last().is_some_and(ExactRat::is_zero) {
        out.pop();
    }
    Ok(out)
}

/// Computes the `order`-th formal derivative `d^order/dx^order` of a polynomial.
fn poly_deriv_n(
    coeffs: &[ExactRat],
    order: u32,
    max_bits: u64,
) -> Result<Vec<ExactRat>, CertError> {
    let mut cur = coeffs.to_vec();
    for _ in 0..order {
        if cur.is_empty() {
            break;
        }
        cur = poly_deriv_once(&cur, max_bits)?;
    }
    Ok(cur)
}

/// Evaluates a polynomial coefficient vector at `x` by Horner's rule.
fn poly_eval_horner(
    coeffs: &[ExactRat],
    x: &ExactRat,
    max_bits: u64,
) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for c in coeffs.iter().rev() {
        let prod = acc.checked_mul(x, max_bits)?;
        acc = prod.checked_add(c, max_bits)?;
    }
    Ok(acc)
}

/// Checks `d^order/dx^order input == deriv` over `Q` against explicit canonical witnesses.
pub fn check_poly_deriv_q(
    order: u32,
    input: &CertExpr,
    deriv: &CertExpr,
    var: &str,
    input_coeffs: &[CertRat],
    deriv_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    if order == 0 {
        return Err(CertError::NonCanonicalWitness);
    }
    if order > budget.max_exponent {
        return Err(CertError::BudgetExceeded("exponent"));
    }
    let in_w = decode_canonical_witness(input_coeffs, budget)?;
    let out_w = decode_canonical_witness(deriv_coeffs, budget)?;
    let in_norm = normalize_poly_q(input, var, budget)?;
    let out_norm = normalize_poly_q(deriv, var, budget)?;
    if in_norm != in_w || out_norm != out_w {
        return Err(CertError::ConclusionMismatch);
    }
    let computed = poly_deriv_n(&in_w, order, budget.max_int_bits)?;
    if computed != out_w {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks `d/dx antideriv == integrand` over `Q` against explicit canonical witnesses.
pub fn check_poly_antideriv_q(
    integrand: &CertExpr,
    antideriv: &CertExpr,
    var: &str,
    integrand_coeffs: &[CertRat],
    antideriv_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let p_w = decode_canonical_witness(integrand_coeffs, budget)?;
    let f_w = decode_canonical_witness(antideriv_coeffs, budget)?;
    let p_norm = normalize_poly_q(integrand, var, budget)?;
    let f_norm = normalize_poly_q(antideriv, var, budget)?;
    if p_norm != p_w || f_norm != f_w {
        return Err(CertError::ConclusionMismatch);
    }
    let df = poly_deriv_once(&f_w, budget.max_int_bits)?;
    if df != p_w {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks `integral_{lower}^{upper} integrand dx == value` over `Q` via FTC:
/// verifies `F'(x) = integrand(x)` and `F(upper) - F(lower) = value`.
#[allow(clippy::too_many_arguments)]
pub fn check_poly_definite_q(
    integrand: &CertExpr,
    lower: &CertRat,
    upper: &CertRat,
    claimed_value: &CertRat,
    var: &str,
    integrand_coeffs: &[CertRat],
    antideriv_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let a = lower.to_exact(budget.max_int_bits)?;
    let b = upper.to_exact(budget.max_int_bits)?;
    let expected = claimed_value.to_exact(budget.max_int_bits)?;
    let p_w = decode_canonical_witness(integrand_coeffs, budget)?;
    let f_w = decode_canonical_witness(antideriv_coeffs, budget)?;
    let p_norm = normalize_poly_q(integrand, var, budget)?;
    if p_norm != p_w {
        return Err(CertError::ConclusionMismatch);
    }
    let df = poly_deriv_once(&f_w, budget.max_int_bits)?;
    if df != p_w {
        return Err(CertError::ConclusionMismatch);
    }
    let fb = poly_eval_horner(&f_w, &b, budget.max_int_bits)?;
    let fa = poly_eval_horner(&f_w, &a, budget.max_int_bits)?;
    let diff = fb.checked_sub(&fa, budget.max_int_bits)?;
    if diff != expected {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
