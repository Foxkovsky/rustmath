//! Independent Micro-TCB rational eigenpair checker (`v != 0` and `A * v = lambda * v`).
//!
//! Mirrors `formal/lean/MatrixEigenCert.lean`, where acceptance proves:
//! 1. `v` is non-zero in `Q^n` and `A * v = lambda * v`,
//! 2. `(A - lambda * I) * v = 0`,
//! 3. `A - lambda * I` has no left inverse over `Q` (hence `det(A - lambda * I) = 0`),
//! 4. `A^k * v = lambda^k * v` for every natural `k`.

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

const MAX_EIGEN_DIM: usize = 16;

/// Verifies that `(eigenvalue, eigenvector)` is a valid nonzero eigenpair of square matrix `matrix`.
pub fn check_matrix_eigen_q(
    matrix: &[Vec<CertRat>],
    eigenvalue: &CertRat,
    eigenvector: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let n = eigenvector.len();
    if n == 0 || matrix.len() != n {
        return Err(CertError::InvalidTargetArity);
    }
    if n > MAX_EIGEN_DIM {
        return Err(CertError::BudgetExceeded("matrix_dim"));
    }
    let max_bits = budget.max_int_bits;
    let lam = eigenvalue.to_exact(max_bits)?;
    let v = decode_vec(eigenvector, n, max_bits)?;
    let mat_a = decode_matrix(matrix, n, max_bits)?;

    if v.iter().all(ExactRat::is_zero) {
        return Err(CertError::NonCanonicalWitness);
    }
    for (i, row) in mat_a.iter().enumerate() {
        let mut acc = ExactRat::zero();
        for (a_ij, v_j) in row.iter().zip(&v) {
            let prod = a_ij.checked_mul(v_j, max_bits)?;
            acc = acc.checked_add(&prod, max_bits)?;
        }
        let rhs = lam.checked_mul(&v[i], max_bits)?;
        if acc != rhs {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

fn decode_vec(raw: &[CertRat], n: usize, max_bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if raw.len() != n {
        return Err(CertError::NonCanonicalWitness);
    }
    raw.iter().map(|r| r.to_exact(max_bits)).collect()
}

fn decode_matrix(
    raw: &[Vec<CertRat>],
    n: usize,
    max_bits: u64,
) -> Result<Vec<Vec<ExactRat>>, CertError> {
    if raw.len() != n {
        return Err(CertError::NonCanonicalWitness);
    }
    raw.iter().map(|row| decode_vec(row, n, max_bits)).collect()
}
