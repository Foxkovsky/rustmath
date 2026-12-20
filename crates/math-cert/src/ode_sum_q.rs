//! Independent Micro-TCB checkers for constant-coefficient linear ODE systems (`OdeSystemQ`)
//! and exact finite polynomial sums via the Discrete FTC (`FiniteSumQ`).
//!
//! Mirrors `formal/lean/OdeSystemCert.lean` and `formal/lean/FiniteSumCert.lean`.

use crate::ode_poly_q::{
    parse_canonical_poly, poly_add, poly_deriv, poly_eval, poly_scale, trim_poly,
};
use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

fn parse_square_matrix(
    rows: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<Vec<Vec<ExactRat>>, CertError> {
    let n = rows.len();
    if n == 0 || n > budget.max_degree {
        return Err(CertError::BudgetExceeded("dimension"));
    }
    let mut out = Vec::with_capacity(n);
    for row in rows {
        if row.len() != n {
            return Err(CertError::ProblemConclusionMismatch);
        }
        let mut parsed = Vec::with_capacity(n);
        for cell in row {
            parsed.push(cell.to_exact(budget.max_int_bits)?);
        }
        out.push(parsed);
    }
    Ok(out)
}

fn parse_poly_vec(
    polys: &[Vec<CertRat>],
    n: usize,
    budget: &Budget,
) -> Result<Vec<Vec<ExactRat>>, CertError> {
    if polys.len() != n {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let mut out = Vec::with_capacity(n);
    for p in polys {
        if p.len() > budget.max_degree + 1 {
            return Err(CertError::BudgetExceeded("degree"));
        }
        out.push(parse_canonical_poly(p, budget.max_int_bits)?);
    }
    Ok(out)
}

/// Verifies `x_i'(t) = (sum_j A_{ij} * x_j(t)) + f_i(t)` for every component `i < n`.
pub fn check_ode_system_q(
    matrix: &[Vec<CertRat>],
    forcing: &[Vec<CertRat>],
    solution_polys: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let a = parse_square_matrix(matrix, budget)?;
    let n = a.len();
    let fs = parse_poly_vec(forcing, n, budget)?;
    let xs = parse_poly_vec(solution_polys, n, budget)?;

    for ((row, fi), xi) in a.iter().zip(fs.iter()).zip(xs.iter()) {
        let mut rhs = Vec::new();
        for (a_ij, xj) in row.iter().zip(xs.iter()) {
            let scaled = poly_scale(a_ij, xj, bits)?;
            rhs = poly_add(&rhs, &scaled, bits)?;
        }
        rhs = poly_add(&rhs, fi, bits)?;
        let lhs = poly_deriv(xi, bits)?;
        if lhs != rhs {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

/// Shifts polynomial `p(k)` to `p(k + 1)` via Horner recursion matching `FiniteSumCert.lean`.
fn poly_shift_one(p: &[ExactRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    let mut shifted: Vec<ExactRat> = Vec::new();
    for coeff in p.iter().rev() {
        let mut k_shifted = Vec::with_capacity(shifted.len() + 1);
        k_shifted.push(ExactRat::zero());
        k_shifted.extend(shifted.iter().cloned());
        let mul_k_plus_1 = poly_add(&shifted, &k_shifted, bits)?;
        shifted = poly_add(std::slice::from_ref(coeff), &mul_k_plus_1, bits)?;
    }
    Ok(trim_poly(shifted))
}

/// Verifies `sum_{j = 0}^{count - 1} f(start + j) = total` via telescoping primitive `G(k)`:
///   1. `G(k + 1) - G(k) = f(k)` identically in `Q[k]`
///   2. `G(start + count) - G(start) = total`
pub fn check_finite_sum_q(
    term_poly: &[CertRat],
    telescoping_poly: &[CertRat],
    start: i64,
    count: u64,
    total: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    if term_poly.len() > budget.max_degree + 1 || telescoping_poly.len() > budget.max_degree + 2 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let bits = budget.max_int_bits;
    let f = parse_canonical_poly(term_poly, bits)?;
    let g = parse_canonical_poly(telescoping_poly, bits)?;
    let claimed_total = total.to_exact(bits)?;

    let g_shift = poly_shift_one(&g, bits)?;
    let neg_one = CertRat::from_int(-1).to_exact(bits)?;
    let neg_g = poly_scale(&neg_one, &g, bits)?;
    let diff = poly_add(&g_shift, &neg_g, bits)?;
    if diff != f {
        return Err(CertError::ConclusionMismatch);
    }

    let end = i128::from(start) + i128::from(count);
    let end_i64 = i64::try_from(end).map_err(|_| CertError::BudgetExceeded("int_bits"))?;
    let g_end = poly_eval(&g, &CertRat::from_int(end_i64).to_exact(bits)?, bits)?;
    let g_start = poly_eval(&g, &CertRat::from_int(start).to_exact(bits)?, bits)?;
    if g_end.checked_sub(&g_start, bits)? != claimed_total {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
