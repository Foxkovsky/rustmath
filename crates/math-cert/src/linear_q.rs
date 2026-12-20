//! Independent Micro-TCB rational linear-system checker (`A * x = b` with `B * A = I`).
//!
//! Proves both soundness (`A * x = b`) and uniqueness/completeness (`B * A = I`, hence
//! any solution `y` satisfies `y = I * y = (B * A) * y = B * (A * y) = B * b = x`)
//! without running Gaussian elimination, Cramer's rule, or any solver heuristic.

use std::collections::BTreeSet;

use crate::rat::{CertRat, ExactRat};
use crate::schema::CertExpr;
use crate::{Budget, CertError};

const MAX_SYSTEM_DIM: usize = 16;

/// Verifies that `claimed_values` is the unique solution of the square linear system
/// `equations` in `targets`, certified by the explicit left-inverse matrix `inverse`.
pub fn check_linear_system_q(
    equations: &[CertExpr],
    targets: &[String],
    claimed_values: &[CertRat],
    inverse: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<(), CertError> {
    let n = targets.len();
    if n == 0 || equations.len() != n || claimed_values.len() != n || inverse.len() != n {
        return Err(CertError::InvalidTargetArity);
    }
    if n > MAX_SYSTEM_DIM {
        return Err(CertError::BudgetExceeded("matrix_dim"));
    }
    let mut seen_targets = BTreeSet::new();
    for var in targets {
        if !seen_targets.insert(var.as_str()) {
            return Err(CertError::InvalidTargetArity);
        }
    }
    let x = decode_vec(claimed_values, n, budget.max_int_bits)?;
    let inv = decode_matrix(inverse, n, budget.max_int_bits)?;
    let (mat_a, vec_b) = extract_system_matrix(equations, targets, budget)?;
    verify_ax_eq_b(&mat_a, &x, &vec_b, budget.max_int_bits)?;
    verify_ba_eq_identity(&inv, &mat_a, budget.max_int_bits)?;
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

pub(crate) fn extract_system_matrix(
    equations: &[CertExpr],
    targets: &[String],
    budget: &Budget,
) -> Result<(Vec<Vec<ExactRat>>, Vec<ExactRat>), CertError> {
    let n = targets.len();
    let mut mat_a = Vec::with_capacity(n);
    let mut vec_b = Vec::with_capacity(n);
    for eq in equations {
        let CertExpr::Eq { lhs, rhs } = eq else {
            return Err(CertError::ProblemConclusionMismatch);
        };
        let mut nodes = 0usize;
        let (l_coeffs, l_const) = extract_linear(lhs, targets, budget, 0, &mut nodes)?;
        let (r_coeffs, r_const) = extract_linear(rhs, targets, budget, 0, &mut nodes)?;
        let mut row = Vec::with_capacity(n);
        for j in 0..n {
            row.push(l_coeffs[j].checked_sub(&r_coeffs[j], budget.max_int_bits)?);
        }
        // `lhs = rhs` <=> `(l_coeffs - r_coeffs) * x = r_const - l_const`
        let rhs_val = r_const.checked_sub(&l_const, budget.max_int_bits)?;
        mat_a.push(row);
        vec_b.push(rhs_val);
    }
    Ok((mat_a, vec_b))
}

fn verify_ax_eq_b(
    mat_a: &[Vec<ExactRat>],
    x: &[ExactRat],
    vec_b: &[ExactRat],
    max_bits: u64,
) -> Result<(), CertError> {
    for (row, rhs) in mat_a.iter().zip(vec_b) {
        let sum = dot_product(row, x, max_bits)?;
        if &sum != rhs {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

fn verify_ba_eq_identity(
    inv: &[Vec<ExactRat>],
    mat_a: &[Vec<ExactRat>],
    max_bits: u64,
) -> Result<(), CertError> {
    let n = inv.len();
    for (i, inv_row) in inv.iter().enumerate() {
        let mut prod_row = vec![ExactRat::zero(); n];
        for (b_ij, a_row) in inv_row.iter().zip(mat_a) {
            for (slot, a_jk) in prod_row.iter_mut().zip(a_row) {
                let term = b_ij.checked_mul(a_jk, max_bits)?;
                *slot = slot.checked_add(&term, max_bits)?;
            }
        }
        for (k, actual) in prod_row.iter().enumerate() {
            let expected = if i == k {
                ExactRat::one()
            } else {
                ExactRat::zero()
            };
            if actual != &expected {
                return Err(CertError::ConclusionMismatch);
            }
        }
    }
    Ok(())
}

fn dot_product(a: &[ExactRat], b: &[ExactRat], max_bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for (x, y) in a.iter().zip(b) {
        let term = x.checked_mul(y, max_bits)?;
        acc = acc.checked_add(&term, max_bits)?;
    }
    Ok(acc)
}

type LinForm = (Vec<ExactRat>, ExactRat);

fn extract_linear(
    expr: &CertExpr,
    targets: &[String],
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<LinForm, CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("ast_depth"));
    }
    *nodes = nodes.saturating_add(1);
    if *nodes > budget.max_nodes {
        return Err(CertError::BudgetExceeded("ast_nodes"));
    }
    let n = targets.len();
    match expr {
        CertExpr::Rat { value } => Ok((
            vec![ExactRat::zero(); n],
            value.to_exact(budget.max_int_bits)?,
        )),
        CertExpr::Var { name } => {
            let pos = targets
                .iter()
                .position(|t| t == name)
                .ok_or_else(|| CertError::UnboundVariable(name.clone()))?;
            let mut coeffs = vec![ExactRat::zero(); n];
            coeffs[pos] = ExactRat::one();
            Ok((coeffs, ExactRat::zero()))
        }
        CertExpr::Add { left, right } => {
            let (lc, l0) = extract_linear(left, targets, budget, depth + 1, nodes)?;
            let (rc, r0) = extract_linear(right, targets, budget, depth + 1, nodes)?;
            combine_linear(&lc, &l0, &rc, &r0, true, budget.max_int_bits)
        }
        CertExpr::Sub { left, right } => {
            let (lc, l0) = extract_linear(left, targets, budget, depth + 1, nodes)?;
            let (rc, r0) = extract_linear(right, targets, budget, depth + 1, nodes)?;
            combine_linear(&lc, &l0, &rc, &r0, false, budget.max_int_bits)
        }
        CertExpr::Mul { left, right } => {
            let (lc, l0) = extract_linear(left, targets, budget, depth + 1, nodes)?;
            let (rc, r0) = extract_linear(right, targets, budget, depth + 1, nodes)?;
            mul_linear(&lc, &l0, &rc, &r0, budget.max_int_bits)
        }
        CertExpr::Pow { base, exp } => match *exp {
            0 => {
                extract_linear(base, targets, budget, depth + 1, nodes)?;
                Ok((vec![ExactRat::zero(); n], ExactRat::one()))
            }
            1 => extract_linear(base, targets, budget, depth + 1, nodes),
            _ => Err(CertError::UnsupportedOperator),
        },
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn combine_linear(
    lc: &[ExactRat],
    l0: &ExactRat,
    rc: &[ExactRat],
    r0: &ExactRat,
    is_add: bool,
    max_bits: u64,
) -> Result<LinForm, CertError> {
    let mut out = Vec::with_capacity(lc.len());
    for (a, b) in lc.iter().zip(rc) {
        out.push(if is_add {
            a.checked_add(b, max_bits)?
        } else {
            a.checked_sub(b, max_bits)?
        });
    }
    let c = if is_add {
        l0.checked_add(r0, max_bits)?
    } else {
        l0.checked_sub(r0, max_bits)?
    };
    Ok((out, c))
}

fn mul_linear(
    lc: &[ExactRat],
    l0: &ExactRat,
    rc: &[ExactRat],
    r0: &ExactRat,
    max_bits: u64,
) -> Result<LinForm, CertError> {
    let l_const = lc.iter().all(ExactRat::is_zero);
    let r_const = rc.iter().all(ExactRat::is_zero);
    if l_const {
        scale_linear(rc, r0, l0, max_bits)
    } else if r_const {
        scale_linear(lc, l0, r0, max_bits)
    } else {
        Err(CertError::UnsupportedOperator)
    }
}

fn scale_linear(
    coeffs: &[ExactRat],
    constant: &ExactRat,
    scalar: &ExactRat,
    max_bits: u64,
) -> Result<LinForm, CertError> {
    let mut out = Vec::with_capacity(coeffs.len());
    for c in coeffs {
        out.push(c.checked_mul(scalar, max_bits)?);
    }
    Ok((out, constant.checked_mul(scalar, max_bits)?))
}
