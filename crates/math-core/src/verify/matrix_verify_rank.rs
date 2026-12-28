//! Rank r requires non-simultaneous vanishing at size r and zero minors at size r+1.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr};
use crate::poly::multivar::MultiPoly;

use super::matrix_verify::determinant;
use super::matrix_verify_core::{Matrix, is_zero};

/// Checks `expected` rank exactly, including symbolic and complex matrix entries.
pub(super) fn check_rank(matrix: &Matrix, expected: usize, domain: &Domain) -> bool {
    let rows = matrix.len();
    let Some(width) = matrix.first().map(Vec::len) else {
        return false;
    };
    if matrix.iter().any(|row| row.len() != width) || expected > rows.min(width) {
        return false;
    }
    lower_bound(matrix, expected, domain) && upper_bound(matrix, expected, width, domain)
}

/// Expand in the polynomial ring directly. Building a symbolic determinant
/// first repeats each entry many times and can exceed the expression limit.
fn polynomial_minor(matrix: &Matrix) -> Option<MultiPoly> {
    let rows = matrix
        .iter()
        .map(|r| {
            r.iter()
                .map(|e| MultiPoly::from_expr(e).ok().flatten())
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()?;
    super::system_verify::determinant(&rows)
}

fn lower_bound(matrix: &Matrix, rank: usize, domain: &Domain) -> bool {
    if rank == 0 {
        return true;
    }
    let mut polynomials = Vec::new();
    for minor in submatrices(matrix, rank) {
        if let Some(p) = polynomial_minor(&minor) {
            polynomials.push(p);
            continue;
        }
        let Some(value) = determinant(&minor) else {
            continue;
        };
        if proven_nonzero(&value, domain) {
            return true;
        }
        if let Ok(Some(poly)) = MultiPoly::from_expr(&value) {
            polynomials.push(poly);
        }
    }
    super::system_verify_param::some_nonzero(domain, polynomials)
}

fn upper_bound(matrix: &Matrix, rank: usize, width: usize, domain: &Domain) -> bool {
    let next = rank + 1;
    if next > matrix.len().min(width) {
        return true;
    }
    let zeros = super::sym_surd::zero_constraints(domain);
    submatrices(matrix, next).iter().all(|minor| {
        if let Some(p) = polynomial_minor(minor) {
            super::zero_simplify::poly_zero_mod(&p, &zeros)
        } else {
            determinant(minor).is_some_and(|value| proven_zero(&value, domain.base_set, &zeros))
        }
    })
}

/// A minor certifies rank only when it is positively proven nonzero under `domain`.
pub(super) fn proven_nonzero(expr: &Expr, domain: &Domain) -> bool {
    if !expr.free_symbols().is_empty() {
        let mut req = BTreeSet::new();
        req.insert(Constraint::NonZero(expr.clone()));
        return super::domain_check_imply::covers_set(domain, &req).is_ok();
    }
    if domain.base_set == BaseSet::Complex && super::complex_verify_core::is_provably_nonzero(expr)
    {
        return true;
    }
    super::exact_eval::constant_expr_value(expr).is_some_and(|value| !value.is_zero())
        || super::domain_filter_log_ext::is_interval_nonzero(expr)
}

fn proven_zero(expr: &Expr, base_set: BaseSet, zeros: &[MultiPoly]) -> bool {
    match MultiPoly::from_expr(expr) {
        Ok(Some(poly)) => super::zero_simplify::poly_zero_mod(&poly, zeros),
        _ if base_set == crate::ast::BaseSet::Complex => {
            super::eval::eval_diff_is_zero_in(expr, &Expr::int(0), base_set)
        }
        _ => is_zero(expr),
    }
}

fn submatrices(matrix: &Matrix, size: usize) -> Vec<Matrix> {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    let row_sets = combinations(matrix.len(), size);
    let column_sets = combinations(width, size);
    let mut out = Vec::new();
    for rows in &row_sets {
        for columns in &column_sets {
            out.push(
                rows.iter()
                    .map(|row| {
                        columns
                            .iter()
                            .map(|column| matrix[*row][*column].clone())
                            .collect()
                    })
                    .collect(),
            );
        }
    }
    out
}

pub(super) fn combinations(total: usize, size: usize) -> Vec<Vec<usize>> {
    if size == 0 {
        return vec![Vec::new()];
    }
    if size > total {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut current = Vec::with_capacity(size);
    collect(total, size, 0, &mut current, &mut out);
    out
}

fn collect(
    total: usize,
    size: usize,
    start: usize,
    current: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) {
    if current.len() == size {
        out.push(current.clone());
        return;
    }
    let remaining = size - current.len();
    for index in start..=total - remaining {
        current.push(index);
        collect(total, size, index + 1, current, out);
        current.pop();
    }
}
