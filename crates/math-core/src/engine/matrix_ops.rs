//! Exact matrix arithmetic, determinant, inverse and rank.

#![forbid(unsafe_code)]

use crate::ast::{Expr, MAX_MATRIX_DIM, Unsupported};
use crate::canon::canon;

/// Rectangular matrix of exact expressions.
pub(crate) type Matrix = Vec<Vec<Expr>>;

const DIM: &str = "matrix_dim_or_nesting";
const SINGULAR: &str = "singular_matrix";

fn dim_error() -> Unsupported {
    Unsupported::OutOfScope(DIM)
}

/// Validates a rectangular `1..=MAX_MATRIX_DIM` matrix.
pub(crate) fn validate(rows: &[Vec<Expr>]) -> Result<Matrix, Unsupported> {
    if rows.is_empty() || rows.len() > MAX_MATRIX_DIM {
        return Err(dim_error());
    }
    let width = rows[0].len();
    if width == 0 || width > MAX_MATRIX_DIM || rows.iter().any(|row| row.len() != width) {
        return Err(dim_error());
    }
    Ok(rows.to_vec())
}

/// Returns the dimension of a square matrix.
pub(crate) fn square(matrix: &Matrix) -> Result<usize, Unsupported> {
    let size = matrix.len();
    if size == 0 || size > MAX_MATRIX_DIM || matrix.iter().any(|row| row.len() != size) {
        return Err(dim_error());
    }
    Ok(size)
}

/// Returns true when a canonical expression is exact zero.
pub(crate) fn is_zero(expr: &Expr) -> Result<bool, Unsupported> {
    let value = canon(expr)?;
    match &value {
        Expr::Int(number) if number.is_zero() => return Ok(true),
        Expr::Rat(number) if number.is_zero() => return Ok(true),
        _ => {}
    }
    if value.free_symbols().is_empty()
        && let Ok(complex) = super::complex::eval(&value, 0)
    {
        return Ok(complex.re.is_zero() && complex.im.is_zero());
    }
    if !value.free_symbols().is_empty()
        && let Ok(Some((simplified, _))) = super::multivar_rat::simplify(&value)
        && simplified == Expr::int(0)
    {
        return Ok(true);
    }
    Ok(false)
}

fn negate(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

/// Adds two matrices of equal shape.
pub(crate) fn add(left: &Matrix, right: &Matrix) -> Result<Matrix, Unsupported> {
    if !same_shape(left, right) {
        return Err(dim_error());
    }
    Ok(left
        .iter()
        .zip(right)
        .map(|(a, b)| {
            a.iter()
                .zip(b)
                .map(|(x, y)| Expr::add(vec![x.clone(), y.clone()]))
                .collect()
        })
        .collect())
}

fn same_shape(left: &Matrix, right: &Matrix) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a.len() == b.len())
}

/// Multiplies a matrix by a scalar expression on the left.
pub(crate) fn scale(factor: &Expr, matrix: &Matrix) -> Matrix {
    matrix
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| Expr::mul(vec![factor.clone(), cell.clone()]))
                .collect()
        })
        .collect()
}

/// Multiplies two matrices in the given fixed order.
pub(crate) fn multiply(left: &Matrix, right: &Matrix) -> Result<Matrix, Unsupported> {
    if left.is_empty() || right.is_empty() || left[0].len() != right.len() {
        return Err(dim_error());
    }
    let width = right[0].len();
    let nodes = |m: &Matrix| m.iter().flatten().map(Expr::node_count).sum::<usize>();
    let cost = width
        .saturating_mul(nodes(left))
        .saturating_add(left.len().saturating_mul(nodes(right)));
    if cost > 32768 {
        return Err(Unsupported::OutOfScope("matrix_product_budget"));
    }
    let mut out = vec![vec![Expr::int(0); width]; left.len()];
    for (index, row) in left.iter().enumerate() {
        for column in 0..width {
            let terms = (0..right.len())
                .map(|k| Expr::mul(vec![row[k].clone(), right[k][column].clone()]))
                .collect::<Vec<_>>();
            out[index][column] = Expr::add(terms);
        }
    }
    Ok(out)
}

/// Returns the identity matrix of the given size.
pub(crate) fn identity(size: usize) -> Matrix {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|column| Expr::int(if row == column { 1 } else { 0 }))
                .collect()
        })
        .collect()
}

/// Raises a square matrix to an integer power, delegating negatives to inverse.
pub(crate) fn power(matrix: &Matrix, exponent: i64) -> Result<Matrix, Unsupported> {
    square(matrix)?;
    if exponent < 0 {
        let inverted = inverse(matrix)?;
        return power_positive(&inverted, exponent.unsigned_abs());
    }
    power_positive(matrix, exponent.unsigned_abs())
}

fn power_positive(matrix: &Matrix, exponent: u64) -> Result<Matrix, Unsupported> {
    let mut result = identity(matrix.len());
    let mut square = matrix.clone();
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = folded_product(&result, &square)?;
        }
        remaining >>= 1;
        if remaining > 0 {
            square = folded_product(&square, &square)?;
        }
    }
    Ok(result)
}

/// Laplace expansion determinant.
pub(crate) fn determinant(matrix: &Matrix) -> Result<Expr, Unsupported> {
    let size = square(matrix)?;
    if size == 1 {
        return Ok(matrix[0][0].clone());
    }
    let mut terms = Vec::new();
    for column in 0..size {
        let minor = minor(matrix, column);
        let value = determinant(&minor)?;
        let mut factors = vec![matrix[0][column].clone(), value];
        if column % 2 == 1 {
            factors.insert(0, Expr::int(-1));
        }
        terms.push(Expr::mul(factors));
    }
    Ok(Expr::add(terms))
}

fn minor(matrix: &Matrix, skip: usize) -> Matrix {
    matrix
        .iter()
        .skip(1)
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(column, _)| *column != skip)
                .map(|(_, cell)| cell.clone())
                .collect()
        })
        .collect()
}

/// Reduced row echelon form over exact expressions.
pub(crate) fn rref(matrix: &Matrix) -> Result<Matrix, Unsupported> {
    let Some(width) = matrix.first().map(Vec::len) else {
        return Err(dim_error());
    };
    if matrix.iter().any(|row| row.len() != width) {
        return Err(dim_error());
    }
    let mut rows = matrix.clone();
    let mut pivot = 0usize;
    for column in 0..width {
        if pivot == rows.len() {
            break;
        }
        let Some(found) = find_pivot(&rows, pivot, column)? else {
            continue;
        };
        rows.swap(pivot, found);
        let value = rows[pivot][column].clone();
        normalize_row(&mut rows[pivot], &value)?;
        for index in 0..rows.len() {
            if index != pivot {
                eliminate(&mut rows, index, pivot, column)?;
            }
        }
        pivot += 1;
    }
    Ok(rows)
}

fn find_pivot(
    rows: &[Vec<Expr>],
    start: usize,
    column: usize,
) -> Result<Option<usize>, Unsupported> {
    for (index, row) in rows.iter().enumerate().skip(start) {
        if !is_zero(&row[column])? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn normalize_row(row: &mut [Expr], pivot: &Expr) -> Result<(), Unsupported> {
    let inverse = Expr::pow(pivot.clone(), Expr::int(-1));
    for cell in row {
        *cell = canon(&Expr::mul(vec![cell.clone(), inverse.clone()]))?;
    }
    Ok(())
}

fn eliminate(
    rows: &mut [Vec<Expr>],
    target: usize,
    pivot_row: usize,
    column: usize,
) -> Result<(), Unsupported> {
    let factor = rows[target][column].clone();
    if is_zero(&factor)? {
        return Ok(());
    }
    let pivot_values = rows[pivot_row].clone();
    for (index, pivot) in pivot_values.iter().enumerate() {
        let term = Expr::mul(vec![factor.clone(), pivot.clone()]);
        rows[target][index] = canon(&Expr::add(vec![rows[target][index].clone(), negate(&term)]))?;
    }
    rows[target][column] = Expr::int(0);
    Ok(())
}

/// Ranks a matrix by exact row reduction.
pub(crate) fn rank(matrix: &Matrix) -> Result<usize, Unsupported> {
    let reduced = rref(matrix)?;
    let mut rank = 0usize;
    for row in &reduced {
        let mut nonzero = false;
        for cell in row {
            if !is_zero(cell)? {
                nonzero = true;
                break;
            }
        }
        if nonzero {
            rank += 1;
        }
    }
    Ok(rank)
}

/// Exact Gauss-Jordan inverse of a square matrix (with real-only 2x2 trig adjugate support).
pub(crate) fn inverse(matrix: &Matrix) -> Result<Matrix, Unsupported> {
    inverse_in(matrix, false)
}

/// Exact Gauss-Jordan inverse respecting real vs complex base set.
pub(crate) fn inverse_in(matrix: &Matrix, allow_complex: bool) -> Result<Matrix, Unsupported> {
    let size = square(matrix)?;
    if !allow_complex
        && size == 2
        && let Some(adj_inv) = inverse_2x2_trig(matrix)?
    {
        return Ok(adj_inv);
    }
    if is_zero(&determinant(matrix)?)? {
        return Err(Unsupported::OutOfScope(SINGULAR));
    }
    let mut augmented = matrix.clone();
    for (index, row) in augmented.iter_mut().enumerate() {
        for column in 0..size {
            row.push(Expr::int(if index == column { 1 } else { 0 }));
        }
    }
    let reduced = rref(&augmented)?;
    let mut inverse = vec![vec![Expr::int(0); size]; size];
    for (row, cells) in reduced.iter().enumerate() {
        for column in 0..size {
            let target = Expr::int(if row == column { 1 } else { 0 });
            if !is_zero(&Expr::add(vec![cells[column].clone(), negate(&target)]))? {
                return Err(Unsupported::OutOfScope(SINGULAR));
            }
            inverse[row][column] = simplify_cell(&cells[size + column])?;
        }
    }
    Ok(inverse)
}

fn simplify_cell(expr: &Expr) -> Result<Expr, Unsupported> {
    let value = canon(expr)?;
    match super::multivar_rat::simplify(&value)? {
        Some((simplified, guards)) if guards.is_empty() => Ok(simplified),
        _ => Ok(value),
    }
}

/// Computes the exact 2x2 adjugate inverse when `det = ad - bc` simplifies to a nonzero
/// constant via trigonometric/hyperbolic identities (e.g., rotation matrix `cos^2 + sin^2 = 1`).
fn inverse_2x2_trig(matrix: &Matrix) -> Result<Option<Matrix>, Unsupported> {
    let (a, b, c, d) = (&matrix[0][0], &matrix[0][1], &matrix[1][0], &matrix[1][1]);
    let has_trig = [a, b, c, d].iter().any(|e| contains_trig(e, 0));
    if !has_trig {
        return Ok(None);
    }
    let det_raw = canon(&Expr::add(vec![
        Expr::mul(vec![a.clone(), d.clone()]),
        negate(&Expr::mul(vec![b.clone(), c.clone()])),
    ]))?;
    let det = match super::m3_trig_rat::simplify(&det_raw)? {
        Some(outcome) => match outcome.answer {
            Some(crate::ast::Answer::Expr(val)) => canon(&val)?,
            _ => det_raw,
        },
        None => super::m3_trig_identities::symbolic_rewrite(&det_raw)
            .and_then(|e| canon(&e).ok())
            .unwrap_or(det_raw),
    };
    let Some(det_rat) = crate::canon::eval::as_rat(&det) else {
        return Ok(None);
    };
    if det_rat.is_zero() {
        return Ok(None);
    }
    let inv_det = Expr::pow(det, Expr::int(-1));
    let scale = |cell: Expr| canon(&Expr::mul(vec![inv_det.clone(), cell]));
    Ok(Some(vec![
        vec![scale(d.clone())?, scale(negate(b))?],
        vec![scale(negate(c))?, scale(a.clone())?],
    ]))
}

fn contains_trig(expr: &Expr, depth: usize) -> bool {
    use crate::ast::FuncKind;
    if depth > 64 {
        return false;
    }
    matches!(
        expr,
        Expr::Func(
            FuncKind::Sin | FuncKind::Cos | FuncKind::Sinh | FuncKind::Cosh,
            _
        )
    ) || expr.any_child(|c| contains_trig(c, depth + 1))
}

/// Keep powers bounded before the next squaring duplicates each dot product.
pub(super) fn folded_product(left: &Matrix, right: &Matrix) -> Result<Matrix, Unsupported> {
    let mut product = multiply(left, right)?;
    let mut budget = 8192usize;
    for cell in product.iter_mut().flatten() {
        *cell = canon(cell)?;
        budget = budget
            .checked_sub(cell.node_count())
            .ok_or(Unsupported::OutOfScope("matrix_power_budget"))?;
    }
    Ok(product)
}
