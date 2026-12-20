//! Independent Micro-TCB checkers for invertible elementary matrix row operations
//! (`MatrixRowStepQ`) and exact rational-function limits (`RatLimitQ`).
//!
//! Mirrors `formal/lean/MatrixRowStepCert.lean` and `formal/lean/RatLimitCert.lean`.

use crate::ode_poly_q::{parse_canonical_poly, poly_eval, trim_poly};
use crate::rat::{CertRat, ExactRat};
use crate::schema_types::RowOpSpec;
use crate::{Budget, CertError};

fn parse_rect_matrix(
    rows: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<Vec<Vec<ExactRat>>, CertError> {
    let m = rows.len();
    if m == 0 || m > budget.max_degree {
        return Err(CertError::BudgetExceeded("dimension"));
    }
    let n = rows[0].len();
    if n == 0 || n > budget.max_degree {
        return Err(CertError::BudgetExceeded("dimension"));
    }
    let mut out = Vec::with_capacity(m);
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

/// Verifies an invertible elementary row operation `apply(op_spec, before) == after`.
pub fn check_matrix_row_step_q(
    before: &[Vec<CertRat>],
    op_spec: &RowOpSpec,
    after: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let a = parse_rect_matrix(before, budget)?;
    let b = parse_rect_matrix(after, budget)?;
    let (m, n) = (a.len(), a[0].len());
    if b.len() != m || b[0].len() != n {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let mut expected = a;
    match op_spec {
        RowOpSpec::Swap { r1, r2 } => {
            if *r1 >= m || *r2 >= m {
                return Err(CertError::ProblemConclusionMismatch);
            }
            expected.swap(*r1, *r2);
        }
        RowOpSpec::Scale { row, factor } => {
            if *row >= m {
                return Err(CertError::ProblemConclusionMismatch);
            }
            let c = factor.to_exact(bits)?;
            if c.is_zero() {
                return Err(CertError::ConclusionMismatch);
            }
            for cell in &mut expected[*row] {
                *cell = c.checked_mul(cell, bits)?;
            }
        }
        RowOpSpec::AddMul { src, dst, factor } => {
            if *src >= m || *dst >= m || src == dst {
                return Err(CertError::ProblemConclusionMismatch);
            }
            let k = factor.to_exact(bits)?;
            let src_row = expected[*src].clone();
            for (dst_cell, src_cell) in expected[*dst].iter_mut().zip(src_row.iter()) {
                let prod = k.checked_mul(src_cell, bits)?;
                *dst_cell = dst_cell.checked_add(&prod, bits)?;
            }
        }
    }
    if expected != b {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn poly_mul(a: &[ExactRat], b: &[ExactRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = vec![ExactRat::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            let prod = ca.checked_mul(cb, bits)?;
            out[i + j] = out[i + j].checked_add(&prod, bits)?;
        }
    }
    Ok(trim_poly(out))
}

fn linear_factor_pow(x0: &ExactRat, m: u32, budget: &Budget) -> Result<Vec<ExactRat>, CertError> {
    if m > budget.max_exponent {
        return Err(CertError::BudgetExceeded("exponent"));
    }
    let factor = vec![x0.neg(), ExactRat::one()];
    let mut acc = vec![ExactRat::one()];
    for _ in 0..m {
        acc = poly_mul(&acc, &factor, budget.max_int_bits)?;
    }
    Ok(acc)
}

/// Verifies `lim_{x -> x0} num(x) / den(x) = value` via `(x - x0)^m` exact cancellation.
#[allow(clippy::too_many_arguments)]
pub fn check_rat_limit_finite_q(
    num: &[CertRat],
    den: &[CertRat],
    x0: &CertRat,
    multiplicity: u32,
    reduced_num: &[CertRat],
    reduced_den: &[CertRat],
    value: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    if num.len() > budget.max_degree + 1
        || den.len() > budget.max_degree + 1
        || reduced_num.len() > budget.max_degree + 1
        || reduced_den.len() > budget.max_degree + 1
    {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let bits = budget.max_int_bits;
    let n = parse_canonical_poly(num, bits)?;
    let d = parse_canonical_poly(den, bits)?;
    let n1 = parse_canonical_poly(reduced_num, bits)?;
    let d1 = parse_canonical_poly(reduced_den, bits)?;
    let x = x0.to_exact(bits)?;
    let lim = value.to_exact(bits)?;

    let fac = linear_factor_pow(&x, multiplicity, budget)?;
    if poly_mul(&fac, &n1, bits)? != n || poly_mul(&fac, &d1, bits)? != d {
        return Err(CertError::ConclusionMismatch);
    }
    let d1_at = poly_eval(&d1, &x, bits)?;
    if d1_at.is_zero() {
        return Err(CertError::ConclusionMismatch);
    }
    let n1_at = poly_eval(&n1, &x, bits)?;
    if n1_at != lim.checked_mul(&d1_at, bits)? {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies `lim_{x -> +/-inf} num(x) / den(x) = value` via degree comparison and leading ratio.
pub fn check_rat_limit_inf_q(
    num: &[CertRat],
    den: &[CertRat],
    value: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    if num.len() > budget.max_degree + 1 || den.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let bits = budget.max_int_bits;
    let n = parse_canonical_poly(num, bits)?;
    let d = parse_canonical_poly(den, bits)?;
    let lim = value.to_exact(bits)?;
    let Some(lead_d) = d.last() else {
        return Err(CertError::ConclusionMismatch);
    };
    if n.len() < d.len() {
        if !lim.is_zero() {
            return Err(CertError::ConclusionMismatch);
        }
        return Ok(());
    }
    if n.len() == d.len() {
        let Some(lead_n) = n.last() else {
            return Err(CertError::ConclusionMismatch);
        };
        if *lead_n != lim.checked_mul(lead_d, bits)? {
            return Err(CertError::ConclusionMismatch);
        }
        return Ok(());
    }
    Err(CertError::ConclusionMismatch)
}
