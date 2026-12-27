//! Conversion at the rational boundary of the legacy solver.
//! Search algorithms stay in math-algebra. Verifiers must not use this module.

use crate::ast::Unsupported;
use crate::canon::eval::to_unsupported;
use crate::num::{Int, Rat};
use math_algebra::{Budget, Q};

pub(crate) type Rows = Vec<Vec<Rat>>;

pub(crate) struct Rref {
    pub(crate) matrix: Rows,
    pub(crate) pivots: Vec<usize>,
    pub(crate) inconsistent: bool,
}

pub(super) fn lift_number(r: &Rat, b: &mut Budget) -> math_algebra::Result<Q> {
    let n = r.numer();
    let d = r.denom();
    if let (Some(a), Some(c)) = (n.to_i64(), d.to_i64()) {
        return Q::ratio(a, c);
    }
    let a = Q::decimal(&n.to_string(), b)?;
    let c = Q::decimal(&d.to_string(), b)?;
    a.div(&c, b)
}

pub(super) fn lower_number(q: &Q) -> Result<Rat, Unsupported> {
    if let Some(i) = q.integer() {
        return Ok(Rat::from_i64(i));
    }
    let n = Int::parse_decimal(&q.numerator()).map_err(to_unsupported)?;
    let d = Int::parse_decimal(&q.denominator()).map_err(to_unsupported)?;
    Rat::new(n, d).map_err(to_unsupported)
}

fn matrix_error(error: math_algebra::Error) -> Unsupported {
    match error {
        math_algebra::Error::Resource(_) => Unsupported::OutOfScope("matrix_budget_exceeded"),
        _ => Unsupported::OutOfScope("invalid_system_matrix"),
    }
}

fn lift(rows: &[Vec<Rat>], b: &mut Budget) -> Result<Vec<Vec<Q>>, Unsupported> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|q| lift_number(q, b).map_err(matrix_error))
                .collect()
        })
        .collect()
}

pub(crate) fn det(matrix: &[Vec<Rat>]) -> Result<Rat, Unsupported> {
    let b = &mut Budget::default();
    let rows = lift(matrix, b)?;
    lower_number(&math_algebra::determinant(&rows, b).map_err(matrix_error)?)
}

/// A pivot in the right-hand side proves inconsistency. Only coefficient
/// pivots are variables, including when the augmented matrix has full rank.
pub(crate) fn rref(matrix: Rows, columns: usize) -> Result<Rref, Unsupported> {
    if matrix
        .iter()
        .any(|r| r.len().checked_sub(1) != Some(columns))
    {
        return Err(Unsupported::OutOfScope("invalid_system_matrix"));
    }
    let b = &mut Budget::default();
    let rows = lift(&matrix, b)?;
    let reduced = math_algebra::rref(&rows, b).map_err(matrix_error)?;
    let mut pivots = reduced.pivots;
    let inconsistent = pivots.last() == Some(&columns);
    if inconsistent {
        pivots.pop();
    }
    let matrix = reduced
        .matrix
        .iter()
        .map(|r| r.iter().map(lower_number).collect::<Result<Vec<_>, _>>())
        .collect::<Result<_, _>>()?;
    Ok(Rref {
        matrix,
        pivots,
        inconsistent,
    })
}
