//! Raw cellwise expansion of matrix arithmetic expressions.
//!
//! Cells stay unevaluated (`1*2 + 3*4`) so the didactic step differs from the
//! evaluated result while the `MatrixCheck` verifier recomputes both sides.

#![forbid(unsafe_code)]

use crate::ast::{Expr, Unsupported};

use super::matrix_ops::{self, Matrix};

const MAX_CELL_DEPTH: usize = 32;
const MAX_CELL_POWER: u32 = 8;

/// Expands matrix arithmetic into an unevaluated cell matrix.
pub(crate) fn cellwise(expr: &Expr, depth: usize) -> Result<Option<Matrix>, Unsupported> {
    if depth > MAX_CELL_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Matrix(rows) => matrix_ops::validate(rows).map(Some),
        Expr::Add(items) => fold_add(items, next),
        Expr::Mul(items) => fold_mul(items, next),
        Expr::Pow(base, exponent) => power_cells(base, exponent, next),
        _ => Ok(None),
    }
}

fn fold_add(items: &[Expr], depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let mut total: Option<Matrix> = None;
    for item in items {
        let Some(current) = cellwise(item, depth)? else {
            return Ok(None);
        };
        total = match total {
            None => Some(current),
            Some(left) => Some(matrix_ops::add(&left, &current)?),
        };
    }
    Ok(total)
}

enum Product {
    Scalar(Expr),
    Matrix(Matrix),
}

fn fold_mul(items: &[Expr], depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let mut total = Product::Scalar(Expr::int(1));
    for item in items {
        total = match (total, cellwise(item, depth)?) {
            (Product::Scalar(factor), Some(matrix)) => Product::Matrix(if factor == Expr::int(1) {
                matrix
            } else {
                matrix_ops::scale(&factor, &matrix)
            }),
            (Product::Matrix(left), Some(right)) => Product::Matrix(multiply_clean(&left, &right)?),
            (Product::Matrix(left), None) => Product::Matrix(matrix_ops::scale(item, &left)),
            (Product::Scalar(left), None) => Product::Scalar(Expr::mul(vec![left, item.clone()])),
        };
    }
    match total {
        Product::Matrix(matrix) => Ok(Some(matrix)),
        Product::Scalar(_) => Ok(None),
    }
}

fn power_cells(base: &Expr, exponent: &Expr, depth: usize) -> Result<Option<Matrix>, Unsupported> {
    let Some(matrix) = cellwise(base, depth)? else {
        return Ok(None);
    };
    let Some(power) = as_u32(exponent) else {
        return Ok(None);
    };
    if power > MAX_CELL_POWER {
        return Ok(None);
    }
    matrix_ops::square(&matrix)?;
    let mut result = matrix_ops::identity(matrix.len());
    for _ in 0..power {
        result = multiply_clean(&result, &matrix)?;
    }
    Ok(Some(result))
}

fn multiply_clean(left: &Matrix, right: &Matrix) -> Result<Matrix, Unsupported> {
    let raw = matrix_ops::multiply(left, right)?;
    let cleaned: Matrix = raw
        .iter()
        .map(|row| row.iter().cloned().map(clean_cell_sum).collect())
        .collect();
    if cleaned.iter().flatten().any(has_visible_op) {
        Ok(cleaned)
    } else {
        Ok(raw)
    }
}

fn has_visible_op(expr: &Expr) -> bool {
    match expr {
        Expr::Add(terms) => terms.len() >= 2,
        Expr::Mul(factors) => factors.iter().filter(|f| **f != Expr::int(1)).count() >= 2,
        _ => false,
    }
}

fn clean_cell_sum(cell: Expr) -> Expr {
    let Expr::Add(terms) = cell else {
        return cell;
    };
    let nonzero: Vec<Expr> = terms.into_iter().filter(|t| !is_zero_term(t)).collect();
    match nonzero.len() {
        0 => Expr::int(0),
        1 => nonzero.into_iter().next().unwrap_or_else(|| Expr::int(0)),
        _ => Expr::add(nonzero),
    }
}

fn is_zero_term(expr: &Expr) -> bool {
    match expr {
        Expr::Int(v) => v.is_zero(),
        Expr::Rat(v) => v.is_zero(),
        Expr::Mul(items) => items.iter().any(is_zero_term),
        _ => false,
    }
}

fn as_u32(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => u32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => u32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}

/// Compact `[expansion, evaluated_cofactor_terms, total]` chain for 3x3 numeric determinants.
pub(super) fn compact_det3_chain(
    matrix: &Matrix,
    expansion: &Expr,
    after: &Expr,
) -> Option<Vec<Expr>> {
    let row = matrix.first()?;
    let mut terms = Vec::new();
    for (col, entry) in row.iter().enumerate() {
        let minor_det = super::steps_m4_alg::determinant_scalar(&minor_matrix(matrix, 0, col))?;
        let sign = if col % 2 == 0 { 1 } else { -1 };
        let term = crate::canon::canon(&Expr::mul(vec![Expr::int(sign), entry.clone(), minor_det]))
            .ok()?;
        if term != Expr::int(0) {
            terms.push(term);
        }
    }
    let summary = if terms.is_empty() {
        Expr::int(0)
    } else if terms.len() == 1 {
        terms.remove(0)
    } else {
        Expr::add(terms)
    };
    let mut chain = vec![expansion.clone()];
    if summary != *expansion
        && summary != *after
        && crate::verify::calc_chain_equiv(expansion, &summary)
        && crate::verify::calc_chain_equiv(&summary, after)
    {
        chain.push(summary);
    }
    if chain.last() != Some(after) {
        chain.push(after.clone());
    }
    (chain.len() >= 2).then_some(chain)
}

fn minor_matrix(matrix: &Matrix, skip_row: usize, skip_col: usize) -> Matrix {
    matrix
        .iter()
        .enumerate()
        .filter(|&(r, _)| r != skip_row)
        .map(|(_, cells)| {
            cells
                .iter()
                .enumerate()
                .filter(|&(c, _)| c != skip_col)
                .map(|(_, cell)| cell.clone())
                .collect()
        })
        .collect()
}
