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
    let simplified = match super::multivar_rat::simplify(&value) {
        Ok(Some((simplified, guards))) if guards.is_empty() => simplified,
        _ => simplify_complex_det(&value),
    };
    Ok(simplify_trig_det(&simplified))
}

fn contains_i(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(crate::ast::MathConst::I)) || expr.any_child(contains_i)
}

fn simplify_complex_det(expr: &Expr) -> Expr {
    if expr.node_count() > 256 || !contains_i(expr) {
        return expr.clone();
    }
    let Ok(expanded) = crate::canon::canon_expand(expr) else {
        return expr.clone();
    };
    let folded = reduce_i_powers(&expanded, 0);
    crate::canon::canon(&folded).unwrap_or_else(|_| expr.clone())
}

fn reduce_i_powers(expr: &Expr, depth: usize) -> Expr {
    if depth > 32 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::I)) => {
            if let Expr::Int(k) = exp.as_ref()
                && let Some(val) = k.to_i64()
                && val >= 0
            {
                return match val.rem_euclid(4) {
                    0 => Expr::int(1),
                    1 => Expr::Const(crate::ast::MathConst::I),
                    2 => Expr::int(-1),
                    _ => Expr::mul(vec![Expr::int(-1), Expr::Const(crate::ast::MathConst::I)]),
                };
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(|e| reduce_i_powers(e, next)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|e| reduce_i_powers(e, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(reduce_i_powers(b, next), reduce_i_powers(e, next)),
        _ => expr.clone(),
    }
}

fn simplify_trig_det(expr: &Expr) -> Expr {
    if expr.node_count() > 512 || !contains_sin_or_cos(expr) {
        return expr.clone();
    }
    let mut current = expr.clone();
    for _ in 0..2 {
        let rewritten = rewrite_trig_identities(&current, 0);
        if rewritten == current {
            break;
        }
        let Ok(expanded) = crate::canon::canon_expand(&rewritten) else {
            return expr.clone();
        };
        if expanded.node_count() > 1024 {
            return expr.clone();
        }
        current = expanded;
        if current == Expr::int(0) {
            return current;
        }
    }
    let reduced = match super::multivar_rat::simplify(&current) {
        Ok(Some((s, guards))) if guards.is_empty() => s,
        _ => current,
    };
    if reduced == Expr::int(0) || reduced.node_count() < expr.node_count() {
        reduced
    } else {
        expr.clone()
    }
}

fn contains_sin_or_cos(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(crate::ast::FuncKind::Sin | crate::ast::FuncKind::Cos, _)
    ) || expr.any_child(contains_sin_or_cos)
}

fn rewrite_trig_identities(expr: &Expr, depth: usize) -> Expr {
    if depth > 32 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(crate::ast::FuncKind::Cos, args) if args.len() == 1 => {
            if let Some(half) = extract_double_arg(&args[0]) {
                let cos_u = Expr::func(crate::ast::FuncKind::Cos, vec![half]);
                return Expr::add(vec![
                    Expr::mul(vec![Expr::int(2), Expr::pow(cos_u, Expr::int(2))]),
                    Expr::int(-1),
                ]);
            }
            expr.clone()
        }
        Expr::Func(crate::ast::FuncKind::Sin, args) if args.len() == 1 => {
            if let Some(half) = extract_double_arg(&args[0]) {
                let sin_u = Expr::func(crate::ast::FuncKind::Sin, vec![half.clone()]);
                let cos_u = Expr::func(crate::ast::FuncKind::Cos, vec![half]);
                return Expr::mul(vec![Expr::int(2), sin_u, cos_u]);
            }
            expr.clone()
        }
        Expr::Pow(base, exp) => {
            let b = rewrite_trig_identities(base, next);
            let e = rewrite_trig_identities(exp, next);
            rewrite_sin_power(&b, &e).unwrap_or_else(|| Expr::pow(b, e))
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| rewrite_trig_identities(i, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| rewrite_trig_identities(i, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

fn rewrite_sin_power(base: &Expr, exp: &Expr) -> Option<Expr> {
    let (Expr::Func(crate::ast::FuncKind::Sin, args), Expr::Int(val)) = (base, exp) else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let k @ 2..=6 = val.to_i64()? else {
        return None;
    };
    let cos_sq = Expr::pow(
        Expr::func(crate::ast::FuncKind::Cos, vec![arg.clone()]),
        Expr::int(2),
    );
    let one_minus = Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), cos_sq])]);
    let pair = if k / 2 == 1 {
        one_minus
    } else {
        Expr::pow(one_minus, Expr::int(k / 2))
    };
    Some(if k % 2 == 0 {
        pair
    } else {
        Expr::mul(vec![base.clone(), pair])
    })
}

fn extract_double_arg(arg: &Expr) -> Option<Expr> {
    let Expr::Mul(items) = arg else {
        return None;
    };
    let pos = items
        .iter()
        .position(|item| matches!(item, Expr::Int(v) if v.to_i64() == Some(2)))?;
    let mut rest: Vec<Expr> = items
        .iter()
        .enumerate()
        .filter(|(idx, _)| *idx != pos)
        .map(|(_, item)| item.clone())
        .collect();
    match rest.len() {
        0 => None,
        1 => Some(rest.remove(0)),
        _ => Some(Expr::mul(rest)),
    }
}
