//! Expansion of constant products that contain radical sums.

use crate::ast::{Expr, FuncKind, Unsupported};

use super::kernels::{KernelOutcome, expression_step};

/// Expands a closed product of sums holding an exact radical, such as
/// `(sqrt(2)+1)(sqrt(2)-1)`, or extracts square factors from constant surd sums
/// like `sqrt(50) + sqrt(18) - 2*sqrt(8)`.
pub(crate) fn surd_product_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if is_surd_product(current) {
        let expanded = crate::canon::canon_expand(current)?;
        if expanded != *current {
            return expression_step(current, expanded);
        }
    }
    surd_extract_step(current)
}

/// Extracts perfect square factors from constant square roots before combining like surds.
fn surd_extract_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !current.free_symbols().is_empty() || !contains_radical(current) {
        return Ok(None);
    }
    let extracted = extract_squares(current);
    if extracted == *current {
        return Ok(None);
    }
    let after = crate::canon::canon(&extracted)?;
    if crate::display_ast::expr_to_display(&extracted)
        != crate::display_ast::expr_to_display(&after)
        && !crate::verify::is_no_op(current, &extracted)
        && !crate::verify::is_no_op(&extracted, &after)
    {
        return expression_step(current, extracted);
    }
    expression_step(current, after)
}

fn extract_squares(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Expr::Int(n) = &args[0]
                && let Some(val) = n.to_i64()
                && val > 1
            {
                let (out, rem) = split_square_factor(val);
                if out > 1 {
                    return if rem == 1 {
                        Expr::int(out)
                    } else {
                        Expr::mul(vec![
                            Expr::int(out),
                            Expr::func(FuncKind::Sqrt, vec![Expr::int(rem)]),
                        ])
                    };
                }
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(extract_squares).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(extract_squares).collect()),
        _ => expr.clone(),
    }
}

fn split_square_factor(n: i64) -> (i64, i64) {
    let mut rem = n;
    let mut out = 1i64;
    let mut d = 2i64;
    while d * d <= rem {
        while rem % (d * d) == 0 {
            rem /= d * d;
            out *= d;
        }
        d += 1;
    }
    (out, rem)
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
