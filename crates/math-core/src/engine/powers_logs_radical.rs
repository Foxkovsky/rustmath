//! Expansion of constant products that contain radical sums.

use crate::ast::{Expr, FuncKind, Unsupported};

use super::kernels::{KernelOutcome, expression_step};

/// Expands a closed product of sums holding an exact radical, such as
/// `(sqrt(2)+1)(sqrt(2)-1)`.
pub(crate) fn surd_product_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !is_surd_product(current) {
        return Ok(None);
    }
    let expanded = crate::canon::canon_expand(current)?;
    if expanded == *current {
        return Ok(None);
    }
    expression_step(current, expanded)
}

fn is_surd_product(expr: &Expr) -> bool {
    expr.free_symbols().is_empty()
        && contains_radical(expr)
        && matches!(expr, Expr::Mul(items) if items.iter().any(|item| matches!(item, Expr::Add(_))))
}

fn contains_radical(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
        || expr.any_child(contains_radical)
}
