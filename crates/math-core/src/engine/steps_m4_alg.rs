//! Complex-polar and matrix intermediate shapes for M4 depth.
//!
//! Modulus/argument evidence, cofactor expansions and adjugate determinant
//! factor. All derive from the exact solver operands, so the existing
//! `MatrixCheck`/`ComplexIdentity` certificates still verify.

#![forbid(unsafe_code)]

use crate::ast::{ComplexForm, Expr, Unsupported};

use super::matrix_ops::{self, Matrix};

/// Modulus `r = |z|` and principal argument `theta` intermediates.
pub(crate) fn polar_shapes(form: &ComplexForm) -> [Expr; 2] {
    [form.modulus.clone(), form.argument.clone()]
}

/// First-row cofactor expansion of a square matrix determinant.
pub(crate) fn cofactor_expansion(matrix: &Matrix) -> Option<Expr> {
    if matrix.is_empty() || matrix.len() != matrix[0].len() {
        return None;
    }
    if matrix.len() == 1 {
        return matrix[0].first().cloned();
    }
    let mut terms = Vec::new();
    for (column, entry) in matrix[0].iter().enumerate() {
        let minor = minor_excluding(matrix, 0, column);
        let cofactor = matrix_ops::determinant(&minor).ok()?;
        let mut factors = vec![entry.clone(), cofactor];
        if column % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    Some(Expr::add(terms))
}

/// Cofactor expansion along `row`, skipping exact-zero entries.
pub(crate) fn cofactor_expansion_along(matrix: &Matrix, row: usize) -> Option<Expr> {
    if matrix.is_empty() || matrix.len() != matrix[0].len() || row >= matrix.len() {
        return None;
    }
    if matrix.len() == 1 {
        return matrix[0].first().cloned();
    }
    let mut terms = Vec::new();
    for (column, entry) in matrix[row].iter().enumerate() {
        if matrix_ops::is_zero(entry).unwrap_or(false) {
            continue;
        }
        let minor = minor_excluding(matrix, row, column);
        let value = matrix_ops::determinant(&minor).ok()?;
        let mut factors = vec![entry.clone(), value];
        if (row + column) % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    match terms.len() {
        0 => Some(Expr::int(0)),
        1 => terms.into_iter().next(),
        _ => Some(Expr::add(terms)),
    }
}

/// Row with the most exact zeros, earliest row on ties.
pub(crate) fn best_expansion_row(matrix: &Matrix) -> usize {
    let mut best = 0;
    let mut best_zeros = 0;
    for (index, row) in matrix.iter().enumerate() {
        let zeros = row
            .iter()
            .filter(|cell| matrix_ops::is_zero(cell).unwrap_or(false))
            .count();
        if zeros > best_zeros {
            best = index;
            best_zeros = zeros;
        }
    }
    best
}

/// Minor matrix with `skip_row` and `skip` column removed.
fn minor_excluding(matrix: &Matrix, skip_row: usize, skip: usize) -> Matrix {
    matrix
        .iter()
        .enumerate()
        .filter(|(row, _)| *row != skip_row)
        .map(|(_, row)| {
            row.iter()
                .enumerate()
                .filter(|(column, _)| *column != skip)
                .map(|(_, cell)| cell.clone())
                .collect()
        })
        .collect()
}

/// Determinant scalar used as adjugate/inverse evidence.
pub(crate) fn determinant_scalar(matrix: &Matrix) -> Option<Expr> {
    matrix_ops::determinant(matrix).ok()
}

/// Canonical determinant, further simplified when it still has free symbols.
pub(crate) fn determinant_value(matrix: &Matrix) -> Result<Expr, Unsupported> {
    let value = crate::canon::canon(&matrix_ops::determinant(matrix)?)?;
    if value.free_symbols().is_empty() {
        return Ok(value);
    }
    match super::multivar_rat::simplify(&value) {
        Ok(Some((simplified, guards))) if guards.is_empty() => Ok(simplified),
        _ => Ok(value),
    }
}
