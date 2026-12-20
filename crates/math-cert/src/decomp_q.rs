//! Independent Micro-TCB checkers for matrix LU decomposition and nullspace vectors over `Q`.
//!
//! Mirrors `formal/lean/MatrixDecompCert.lean`:
//! 1. `check_lu_decomp_q`: verifies `P * A = L * U` with unit lower-triangular `L` and upper-triangular `U`.
//! 2. `check_nullspace_vec_q`: verifies `A * v = 0` with nonzero `v`.

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

const MAX_DECOMP_DIM: usize = 16;

/// Verifies `P * A = L * U` with `L` unit lower-triangular and `U` upper-triangular over `Q`.
pub fn check_lu_decomp_q(
    p_mat: &[Vec<CertRat>],
    a_mat: &[Vec<CertRat>],
    l_mat: &[Vec<CertRat>],
    u_mat: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<(), CertError> {
    let n = a_mat.len();
    if n == 0 || n > MAX_DECOMP_DIM {
        return Err(CertError::BudgetExceeded("matrix_dim"));
    }
    let bits = budget.max_int_bits;
    let p = parse_square(p_mat, n, bits)?;
    let a = parse_square(a_mat, n, bits)?;
    let l = parse_square(l_mat, n, bits)?;
    let u = parse_square(u_mat, n, bits)?;

    check_triangular(&l, &u)?;

    let pa = mat_mul(&p, &a, bits)?;
    let lu = mat_mul(&l, &u, bits)?;
    if pa != lu {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies `v != 0` and `A * v = 0` over `Q`.
pub fn check_nullspace_vec_q(
    a_mat: &[Vec<CertRat>],
    vec_v: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let m = a_mat.len();
    let n = vec_v.len();
    if m == 0 || n == 0 || m > MAX_DECOMP_DIM || n > MAX_DECOMP_DIM {
        return Err(CertError::BudgetExceeded("matrix_dim"));
    }
    let bits = budget.max_int_bits;
    let mut v = Vec::with_capacity(n);
    let mut nonzero = false;
    for entry in vec_v {
        let ex = entry.to_exact(bits)?;
        if !ex.is_zero() {
            nonzero = true;
        }
        v.push(ex);
    }
    if !nonzero {
        return Err(CertError::NonCanonicalWitness);
    }
    for row in a_mat {
        if row.len() != n {
            return Err(CertError::NonCanonicalWitness);
        }
        let mut acc = ExactRat::zero();
        for (a_ij, v_j) in row.iter().zip(v.iter()) {
            let a_ex = a_ij.to_exact(bits)?;
            let prod = a_ex.checked_mul(v_j, bits)?;
            acc = acc.checked_add(&prod, bits)?;
        }
        if !acc.is_zero() {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

fn parse_square(
    raw: &[Vec<CertRat>],
    n: usize,
    bits: u64,
) -> Result<Vec<Vec<ExactRat>>, CertError> {
    if raw.len() != n {
        return Err(CertError::NonCanonicalWitness);
    }
    let mut out = Vec::with_capacity(n);
    for row in raw {
        if row.len() != n {
            return Err(CertError::NonCanonicalWitness);
        }
        let mut parsed = Vec::with_capacity(n);
        for cell in row {
            parsed.push(cell.to_exact(bits)?);
        }
        out.push(parsed);
    }
    Ok(out)
}

fn check_triangular(l: &[Vec<ExactRat>], u: &[Vec<ExactRat>]) -> Result<(), CertError> {
    let n = l.len();
    let one = ExactRat::one();
    for i in 0..n {
        if l[i][i] != one {
            return Err(CertError::NonCanonicalWitness);
        }
        for entry in l[i].iter().skip(i + 1) {
            if !entry.is_zero() {
                return Err(CertError::NonCanonicalWitness);
            }
        }
        for entry in u[i].iter().take(i) {
            if !entry.is_zero() {
                return Err(CertError::NonCanonicalWitness);
            }
        }
    }
    Ok(())
}

fn mat_mul(
    a: &[Vec<ExactRat>],
    b: &[Vec<ExactRat>],
    bits: u64,
) -> Result<Vec<Vec<ExactRat>>, CertError> {
    let n = a.len();
    let mut out = vec![vec![ExactRat::zero(); n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut acc = ExactRat::zero();
            for k in 0..n {
                let prod = a[i][k].checked_mul(&b[k][j], bits)?;
                acc = acc.checked_add(&prod, bits)?;
            }
            out[i][j] = acc;
        }
    }
    Ok(out)
}
