//! Independent Micro-TCB checkers for Taylor polynomial expansion (`TaylorPolyQ`),
//! exact vector algebra (`VectorAlgebraQ`), and polynomial Laplace transforms (`LaplacePolyQ`).
//!
//! Mirrors `formal/lean/{TaylorExpandCert,VectorAlgebraCert,LaplaceCert}.lean`.

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

const MAX_VEC_DIM: usize = 32;

/// Verifies Taylor coefficients `[c_0, ..., c_n]` of `poly` around `x0`: `P^(k)(x0) = k! * c_k`.
pub fn check_taylor_poly_q(
    poly: &[CertRat],
    x0: &CertRat,
    coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    if poly.len() > budget.max_degree + 1 || coeffs.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    if coeffs.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let bits = budget.max_int_bits;
    let mut cur = parse_canonical_poly(poly, bits)?;
    let center = x0.to_exact(bits)?;
    let mut fact = ExactRat::one();
    for (k, ck_rat) in coeffs.iter().enumerate() {
        let ck = ck_rat.to_exact(bits)?;
        if k > 0 {
            let k_i64 = i64::try_from(k).map_err(|_| CertError::BudgetExceeded("degree"))?;
            let k_ex = CertRat::from_int(k_i64).to_exact(bits)?;
            fact = fact.checked_mul(&k_ex, bits)?;
            cur = poly_deriv(&cur, bits)?;
        }
        let lhs = poly_eval(&cur, &center, bits)?;
        let rhs = fact.checked_mul(&ck, bits)?;
        if lhs != rhs {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

/// Verifies exact dot product `u . v = claimed` over `Q^n`.
pub fn check_vec_dot_q(
    u: &[CertRat],
    v: &[CertRat],
    claimed: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    if u.is_empty() || u.len() != v.len() {
        return Err(CertError::NonCanonicalWitness);
    }
    if u.len() > MAX_VEC_DIM {
        return Err(CertError::BudgetExceeded("vector_dim"));
    }
    let bits = budget.max_int_bits;
    let expected = claimed.to_exact(bits)?;
    let mut acc = ExactRat::zero();
    for (a, b) in u.iter().zip(v.iter()) {
        let prod = a.to_exact(bits)?.checked_mul(&b.to_exact(bits)?, bits)?;
        acc = acc.checked_add(&prod, bits)?;
    }
    if acc != expected {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies exact 3D cross product `u x v = claimed` over `Q^3`.
pub fn check_vec_cross3_q(
    u: &[CertRat],
    v: &[CertRat],
    claimed: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    if u.len() != 3 || v.len() != 3 || claimed.len() != 3 {
        return Err(CertError::NonCanonicalWitness);
    }
    let bits = budget.max_int_bits;
    let u0 = u[0].to_exact(bits)?;
    let u1 = u[1].to_exact(bits)?;
    let u2 = u[2].to_exact(bits)?;
    let v0 = v[0].to_exact(bits)?;
    let v1 = v[1].to_exact(bits)?;
    let v2 = v[2].to_exact(bits)?;
    let c0 = claimed[0].to_exact(bits)?;
    let c1 = claimed[1].to_exact(bits)?;
    let c2 = claimed[2].to_exact(bits)?;

    let r0 = u1
        .checked_mul(&v2, bits)?
        .checked_sub(&u2.checked_mul(&v1, bits)?, bits)?;
    let r1 = u2
        .checked_mul(&v0, bits)?
        .checked_sub(&u0.checked_mul(&v2, bits)?, bits)?;
    let r2 = u0
        .checked_mul(&v1, bits)?
        .checked_sub(&u1.checked_mul(&v0, bits)?, bits)?;
    if r0 != c0 || r1 != c1 || r2 != c2 {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies direct/inverse polynomial Laplace transform `b_k = c_k * k!` over `Q[t]`.
pub fn check_laplace_poly_q(
    time_poly: &[CertRat],
    laplace_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    if time_poly.len() > budget.max_degree + 1 || laplace_coeffs.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let bits = budget.max_int_bits;
    let p = parse_canonical_poly(time_poly, bits)?;
    let b = parse_canonical_poly(laplace_coeffs, bits)?;
    let mut fact = ExactRat::one();
    let mut expected = Vec::with_capacity(p.len());
    for (k, ck) in p.iter().enumerate() {
        if k > 0 {
            let k_i64 = i64::try_from(k).map_err(|_| CertError::BudgetExceeded("degree"))?;
            let k_ex = CertRat::from_int(k_i64).to_exact(bits)?;
            fact = fact.checked_mul(&k_ex, bits)?;
        }
        expected.push(ck.checked_mul(&fact, bits)?);
    }
    while expected.last().is_some_and(ExactRat::is_zero) {
        expected.pop();
    }
    if expected != b {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn parse_canonical_poly(raw: &[CertRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    let mut out = Vec::with_capacity(raw.len());
    for c in raw {
        out.push(c.to_exact(bits)?);
    }
    if out.last().is_some_and(ExactRat::is_zero) {
        return Err(CertError::NonCanonicalWitness);
    }
    Ok(out)
}

fn poly_deriv(p: &[ExactRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (idx, coeff) in p.iter().enumerate().skip(1) {
        let k = i64::try_from(idx).map_err(|_| CertError::BudgetExceeded("degree"))?;
        let k_rat = CertRat::from_int(k).to_exact(bits)?;
        out.push(coeff.checked_mul(&k_rat, bits)?);
    }
    while out.last().is_some_and(ExactRat::is_zero) {
        out.pop();
    }
    Ok(out)
}

fn poly_eval(p: &[ExactRat], x: &ExactRat, bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for coeff in p.iter().rev() {
        acc = acc.checked_mul(x, bits)?.checked_add(coeff, bits)?;
    }
    Ok(acc)
}
