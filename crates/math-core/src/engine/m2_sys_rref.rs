//! Exact Gauss-Jordan reduction with explicit elementary row-operation labels.
//!
//! Every matrix snapshot is paired with the textbook row operation that
//! produced it, so the step list never hides a block of reductions behind one
//! generic rule.

#![forbid(unsafe_code)]

use crate::ast::{Expr, Unsupported};
use crate::num::Rat;

use super::poly_extract::{num_error, rat_expr};
use super::systems::{Rows, Rref};

/// One elementary row operation applied by the reducer.
pub(crate) enum RowOpDesc {
    /// Swap two rows (1-based indices).
    Swap { row_a: usize, row_b: usize },
    /// Multiply one row (1-based) by a nonzero factor.
    Scale { row: usize, factor: Rat },
    /// Add a multiple of one row to another (1-based indices).
    AddMultiple {
        target: usize,
        source: usize,
        factor: Rat,
    },
}

impl RowOpDesc {
    /// Rule id describing this elementary operation.
    pub(crate) fn rule(&self) -> &'static str {
        match self {
            Self::Swap { .. } => "system_row_swap",
            Self::Scale { .. } => "system_row_scale",
            Self::AddMultiple { .. } => "system_row_add",
        }
    }

    /// Positional explanation arguments: row indices first, then the factor.
    pub(crate) fn args(&self) -> Vec<Expr> {
        match self {
            Self::Swap { row_a, row_b } => vec![index_expr(*row_a), index_expr(*row_b)],
            Self::Scale { row, factor } => vec![index_expr(*row), rat_expr(factor)],
            Self::AddMultiple {
                target,
                source,
                factor,
            } => vec![index_expr(*target), index_expr(*source), rat_expr(factor)],
        }
    }
}

fn index_expr(index: usize) -> Expr {
    Expr::int(i64::try_from(index).unwrap_or(i64::MAX))
}

/// One matrix snapshot together with the row operation that produced it.
pub(crate) struct RowOp {
    pub(crate) rows: Rows,
    pub(crate) desc: RowOpDesc,
}

/// Exact Gauss-Jordan reduction that records every non-trivial row operation.
pub(crate) fn trace(mut matrix: Rows, columns: usize) -> Result<(Rref, Vec<RowOp>), Unsupported> {
    let mut trace = Vec::new();
    let mut pivots = Vec::new();
    let mut rank = 0;
    for column in 0..columns {
        let Some(pivot) = (rank..matrix.len()).find(|row| !matrix[*row][column].is_zero()) else {
            continue;
        };
        if pivot != rank {
            matrix.swap(rank, pivot);
            trace.push(RowOp {
                rows: matrix.clone(),
                desc: RowOpDesc::Swap {
                    row_a: rank + 1,
                    row_b: pivot + 1,
                },
            });
        }
        scale_pivot_row(&mut matrix, rank, column, &mut trace)?;
        eliminate_column(&mut matrix, rank, column, columns, &mut trace)?;
        pivots.push(column);
        rank += 1;
    }
    let inconsistent = matrix
        .iter()
        .any(|row| row[..columns].iter().all(Rat::is_zero) && !row[columns].is_zero());
    Ok((
        Rref {
            matrix,
            pivots,
            inconsistent,
        },
        trace,
    ))
}

fn scale_pivot_row(
    matrix: &mut Rows,
    rank: usize,
    column: usize,
    trace: &mut Vec<RowOp>,
) -> Result<(), Unsupported> {
    let divisor = matrix[rank][column].clone();
    if divisor.is_one() {
        return Ok(());
    }
    for value in matrix[rank].iter_mut().skip(column) {
        *value = value.checked_div(&divisor).map_err(num_error)?;
    }
    let factor = Rat::one().checked_div(&divisor).map_err(num_error)?;
    trace.push(RowOp {
        rows: matrix.clone(),
        desc: RowOpDesc::Scale {
            row: rank + 1,
            factor,
        },
    });
    Ok(())
}

fn eliminate_column(
    matrix: &mut Rows,
    rank: usize,
    column: usize,
    columns: usize,
    trace: &mut Vec<RowOp>,
) -> Result<(), Unsupported> {
    for row in 0..matrix.len() {
        if row == rank || matrix[row][column].is_zero() {
            continue;
        }
        let factor = matrix[row][column].clone();
        for index in column..=columns {
            let term = factor
                .checked_mul(&matrix[rank][index])
                .map_err(num_error)?;
            matrix[row][index] = matrix[row][index].checked_sub(&term).map_err(num_error)?;
        }
        trace.push(RowOp {
            rows: matrix.clone(),
            desc: RowOpDesc::AddMultiple {
                target: row + 1,
                source: rank + 1,
                factor: factor.neg_val(),
            },
        });
    }
    Ok(())
}
