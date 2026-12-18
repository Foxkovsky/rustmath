//! Shared exact matrix arithmetic helpers.

#![forbid(unsafe_code)]

use crate::ast::{Expr, MAX_MATRIX_DIM, VerifyFailure};

use super::eval;

pub(super) type Matrix = Vec<Vec<Expr>>;

pub(super) type CheckResult<T> = Result<T, VerifyFailure>;

/// Widest accepted matrix, enough for `[A | I]` and `[A | b]` at 5x5.
pub(super) const MAX_AUGMENTED_WIDTH: usize = 10;
const MAX_MATRIX_DEPTH: usize = 32;
const MAX_MATRIX_NODES: usize = 8192;

pub(super) fn validate(rows: &[Vec<Expr>]) -> CheckResult<Matrix> {
    if rows.is_empty() || rows.len() > MAX_MATRIX_DIM {
        return Err(VerifyFailure::BudgetExceeded("MAX_MATRIX_DIM"));
    }
    let width = rows[0].len();
    if width == 0 || width > MAX_AUGMENTED_WIDTH {
        return Err(VerifyFailure::BudgetExceeded("MAX_MATRIX_DIM"));
    }
    if rows.iter().any(|row| row.len() != width) {
        return Err(VerifyFailure::MatrixMismatch);
    }
    Ok(rows.to_vec())
}

/// Extracts a literal matrix expression.
pub(super) fn matrix_expr(expr: &Expr) -> CheckResult<Matrix> {
    match expr {
        Expr::Matrix(rows) => validate(rows),
        _ => Err(VerifyFailure::MatrixMismatch),
    }
}

pub(super) fn eval_matrix_expr(expr: &Expr) -> CheckResult<Option<Matrix>> {
    let mut budget = MAX_MATRIX_NODES;
    eval_matrix_inner(expr, 0, &mut budget)
}

fn charge_matrix(matrix: &Matrix, budget: &mut usize) -> CheckResult<()> {
    let cost: usize = matrix
        .iter()
        .flat_map(|row| row.iter())
        .map(|cell| cell.node_count())
        .sum();
    if cost > *budget {
        return Err(VerifyFailure::BudgetExceeded("matrix_eval_budget"));
    }
    *budget -= cost;
    Ok(())
}

fn eval_matrix_inner(expr: &Expr, depth: usize, budget: &mut usize) -> CheckResult<Option<Matrix>> {
    if depth > MAX_MATRIX_DEPTH {
        return Err(VerifyFailure::BudgetExceeded("matrix_eval_depth"));
    }
    match expr {
        Expr::Matrix(rows) => {
            let matrix = validate(rows)?;
            charge_matrix(&matrix, budget)?;
            Ok(Some(matrix))
        }
        Expr::Add(items) => fold_add(items, depth + 1, budget),
        Expr::Mul(items) => fold_mul(items, depth + 1, budget),
        Expr::Pow(base, exponent) => eval_power(base, exponent, depth + 1, budget),
        _ => Ok(None),
    }
}

fn fold_add(items: &[Expr], depth: usize, budget: &mut usize) -> CheckResult<Option<Matrix>> {
    let mut total: Option<Matrix> = None;
    for item in items {
        let current = eval_matrix_inner(item, depth, budget)?;
        match (&mut total, current) {
            (None, Some(matrix)) => total = Some(matrix),
            (Some(left), Some(right)) if same_shape(left, &right) => {
                add_assign(left, &right);
                charge_matrix(left, budget)?;
            }
            (Some(_), Some(_)) => return Ok(None),
            _ => return Ok(None),
        }
    }
    Ok(total)
}

fn fold_mul(items: &[Expr], depth: usize, budget: &mut usize) -> CheckResult<Option<Matrix>> {
    let mut total = Product::Scalar(Expr::int(1));
    for item in items {
        total = match (total, eval_matrix_inner(item, depth, budget)?) {
            (Product::Scalar(scale), Some(matrix)) => {
                let scaled = scale_matrix(&scale, &matrix);
                charge_matrix(&scaled, budget)?;
                Product::Matrix(scaled)
            }
            (Product::Matrix(left), Some(right)) => {
                let Some(product) = multiply(&left, &right) else {
                    return Ok(None);
                };
                charge_matrix(&product, budget)?;
                Product::Matrix(product)
            }
            (Product::Matrix(left), None) => {
                let scaled = scale_matrix(item, &left);
                charge_matrix(&scaled, budget)?;
                Product::Matrix(scaled)
            }
            (Product::Scalar(left), None) => Product::Scalar(Expr::mul(vec![left, item.clone()])),
        };
    }
    match total {
        Product::Matrix(matrix) => Ok(Some(matrix)),
        Product::Scalar(_) => Ok(None),
    }
}

enum Product {
    Scalar(Expr),
    Matrix(Matrix),
}

fn eval_power(
    base: &Expr,
    exponent: &Expr,
    depth: usize,
    budget: &mut usize,
) -> CheckResult<Option<Matrix>> {
    let Some(matrix) = eval_matrix_inner(base, depth, budget)? else {
        return Ok(None);
    };
    let Some(power) = int_u32(exponent) else {
        return Ok(None);
    };
    matrix_power(&matrix, power, budget)
}

pub(super) fn int_u32(expr: &Expr) -> Option<u32> {
    match expr {
        Expr::Int(value) => u32::try_from(value.to_i64()?).ok(),
        Expr::Rat(value) if value.is_integer() => u32::try_from(value.numer().to_i64()?).ok(),
        _ => None,
    }
}

fn same_shape(left: &Matrix, right: &Matrix) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| a.len() == b.len())
}

fn add_assign(total: &mut Matrix, right: &Matrix) {
    for (row, extra) in total.iter_mut().zip(right) {
        for (cell, addend) in row.iter_mut().zip(extra) {
            *cell = Expr::add(vec![cell.clone(), addend.clone()]);
        }
    }
}

fn scale_matrix(factor: &Expr, matrix: &Matrix) -> Matrix {
    matrix
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| Expr::mul(vec![factor.clone(), cell.clone()]))
                .collect()
        })
        .collect()
}

/// Multiplies two matrices in the given order.
pub(super) fn multiply(left: &Matrix, right: &Matrix) -> Option<Matrix> {
    if left.is_empty() || right.is_empty() || left[0].len() != right.len() {
        return None;
    }
    let width = right[0].len();
    let mut out = vec![vec![Expr::int(0); width]; left.len()];
    for i in 0..left.len() {
        for j in 0..width {
            let sum = (0..right.len())
                .map(|k| Expr::mul(vec![left[i][k].clone(), right[k][j].clone()]))
                .collect::<Vec<_>>();
            let entry = Expr::add(sum);
            out[i][j] = if let Some(value) = rational_cell(&entry) {
                if value.is_integer() {
                    Expr::Int(value.numer().clone())
                } else {
                    Expr::Rat(value)
                }
            } else {
                entry
            };
        }
    }
    Some(out)
}

/// Fold only field operations, so no branch-sensitive identity enters a complex product.
pub(super) fn rational_cell(expr: &Expr) -> Option<crate::num::Rat> {
    use crate::num::Rat;
    match expr {
        Expr::Int(_) | Expr::Rat(_) => super::exact_eval::as_rat(expr),
        Expr::Add(items) => items
            .iter()
            .try_fold(Rat::zero(), |a, b| a.checked_add(&rational_cell(b)?).ok()),
        Expr::Mul(items) => items
            .iter()
            .try_fold(Rat::one(), |a, b| a.checked_mul(&rational_cell(b)?).ok()),
        Expr::Pow(base, exp) if **exp == Expr::int(-1) => {
            Rat::one().checked_div(&rational_cell(base)?).ok()
        }
        _ => None,
    }
}

const MAX_MATRIX_POWER: u32 = 16;

fn matrix_power(base: &Matrix, exponent: u32, budget: &mut usize) -> CheckResult<Option<Matrix>> {
    if base.is_empty() || base.len() != base[0].len() || exponent > MAX_MATRIX_POWER {
        return Ok(None);
    }
    let size = base.len();
    let mut result = identity(size);
    let mut square = base.clone();
    let mut power = exponent;
    while power > 0 {
        if power & 1 == 1 {
            let Some(next) = multiply(&result, &square) else {
                return Ok(None);
            };
            charge_matrix(&next, budget)?;
            result = next;
        }
        power >>= 1;
        if power > 0 {
            let Some(next) = multiply(&square, &square) else {
                return Ok(None);
            };
            charge_matrix(&next, budget)?;
            square = next;
        }
    }
    Ok(Some(result))
}

pub(super) fn identity(size: usize) -> Matrix {
    (0..size)
        .map(|i| {
            (0..size)
                .map(|j| Expr::int(if i == j { 1 } else { 0 }))
                .collect()
        })
        .collect()
}

pub(super) fn matrix_equal_in(
    left: &Matrix,
    right: &Matrix,
    base_set: crate::ast::BaseSet,
) -> bool {
    let allow_real_trig = matches!(
        base_set,
        crate::ast::BaseSet::Real | crate::ast::BaseSet::Integer
    );
    same_shape(left, right)
        && left.iter().zip(right).all(|(a, b)| {
            a.iter().zip(b).all(|(x, y)| {
                eval::eval_diff_is_zero_in(x, y, base_set)
                    || (allow_real_trig && super::trig_equiv::equivalent(x, y))
            })
        })
}

pub(super) fn is_zero(expr: &Expr) -> bool {
    eval::eval_diff_is_zero(expr, &Expr::int(0))
}

pub(super) fn rank_by<F: Fn(&Expr) -> bool>(matrix: &Matrix, zero: F) -> Option<usize> {
    if matrix.is_empty() {
        return None;
    }
    let width = matrix[0].len();
    if matrix.iter().any(|row| row.len() != width) {
        return None;
    }
    for row in matrix {
        for cell in row {
            if !cell.free_symbols().is_empty() && !zero(cell) {
                return None;
            }
        }
    }
    let mut rows = matrix.clone();
    let mut rank = 0;
    let mut column = 0;
    while rank < rows.len() && column < width {
        let Some(pivot) = (rank..rows.len())
            .find(|row| rows[*row][column].free_symbols().is_empty() && !zero(&rows[*row][column]))
        else {
            column += 1;
            continue;
        };
        rows.swap(rank, pivot);
        let pivot_value = rows[rank][column].clone();
        for row in rank + 1..rows.len() {
            if zero(&rows[row][column]) {
                continue;
            }
            eliminate(&mut rows, row, rank, column, &pivot_value)?;
        }
        rank += 1;
        column += 1;
    }
    Some(rank)
}

fn eliminate(
    rows: &mut [Vec<Expr>],
    row: usize,
    pivot_row: usize,
    column: usize,
    pivot: &Expr,
) -> Option<()> {
    if !pivot.free_symbols().is_empty() {
        return None;
    }
    let factor = Expr::mul(vec![
        rows[row][column].clone(),
        Expr::pow(pivot.clone(), Expr::int(-1)),
    ]);
    for index in column..rows[row].len() {
        let term = Expr::mul(vec![factor.clone(), rows[pivot_row][index].clone()]);
        let subtraction = Expr::mul(vec![Expr::int(-1), term]);
        rows[row][index] = Expr::add(vec![rows[row][index].clone(), subtraction]);
    }
    Some(())
}

/// Transposes a rectangular matrix.
pub(super) fn transpose(matrix: &Matrix) -> Matrix {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    (0..width)
        .map(|column| matrix.iter().map(|row| row[column].clone()).collect())
        .collect()
}

/// Structural exact zero, falling back to algebraic equality for expressions.
pub(super) fn is_zero_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_zero(),
        Expr::Rat(value) => value.is_zero(),
        _ => is_zero(expr),
    }
}

/// Structural exact one.
pub(super) fn is_one(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.to_i64() == Some(1),
        Expr::Rat(value) => value.is_integer() && value.numer().to_i64() == Some(1),
        _ => is_zero_expr(&Expr::add(vec![expr.clone(), Expr::int(-1)])),
    }
}

/// True when the square matrix is a permutation matrix.
pub(super) fn is_permutation(matrix: &Matrix) -> bool {
    is_permutation_rows(matrix) && is_permutation_rows(&transpose(matrix))
}

fn is_permutation_rows(matrix: &Matrix) -> bool {
    for row in matrix {
        let mut ones = 0;
        for cell in row {
            if is_one(cell) {
                ones += 1;
            } else if !is_zero_expr(cell) {
                return false;
            }
        }
        if ones != 1 {
            return false;
        }
    }
    matrix.len() == matrix.first().map(Vec::len).unwrap_or(0)
}

/// Rationalize guarded real logs using fresh atoms for ln(a) and ln(b).
pub(super) fn change_base(value: &Expr, after: &Expr) -> Option<Expr> {
    if value
        .free_symbols()
        .union(&after.free_symbols())
        .any(|s| s.as_str().starts_with('\u{1}'))
    {
        return None;
    }
    log_fraction(value)
}

fn log_fraction(value: &Expr) -> Option<Expr> {
    use crate::ast::FuncKind;
    match value {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let [Expr::Symbol(a), Expr::Symbol(b)] = args.as_slice() else {
                return None;
            };
            let ln = |s: &crate::ast::SymbolId| Expr::sym(&format!("\u{1}ln{s}"));
            Some(Expr::mul(vec![ln(a), Expr::pow(ln(b), Expr::int(-1))]))
        }
        Expr::Add(items) => Some(Expr::add(
            items.iter().map(log_fraction).collect::<Option<_>>()?,
        )),
        Expr::Mul(items) => Some(Expr::mul(
            items.iter().map(log_fraction).collect::<Option<_>>()?,
        )),
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => Some(value.clone()),
        _ => None,
    }
}

// Over C, accept only an exact nonzero constant or the guarded determinant polynomial.
pub(super) fn complex_det_nonzero(domain: &crate::ast::Domain, det: &Expr) -> bool {
    use crate::poly::multivar::MultiPoly;
    if super::complex_verify_core::is_provably_nonzero(det) {
        return true;
    }
    let Ok(Some(poly)) = MultiPoly::from_expr(det) else {
        return false;
    };
    !poly.is_zero()
        && domain.constraints.iter().any(|guard| {
            matches!(guard, crate::ast::Constraint::NonZero(value)
            if matches!(MultiPoly::from_expr(value), Ok(Some(known)) if known == poly))
        })
}
