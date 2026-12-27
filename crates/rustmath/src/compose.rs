//! Construct proof obligations in the graph. Operand boundaries are
//! preserved even when reparsing their concatenated text would change them.

use crate::{Budget, Error, Expr, Result};
use math_kernel::{Builder, Namespace, op};

pub(crate) fn call(head: &str, args: &[&Expr], b: &mut Budget) -> Result<Expr> {
    let mut builder = Builder::new()?;
    b.reserve(args.len().saturating_mul(size_of::<math_kernel::Id>()))?;
    let ids = args
        .iter()
        .map(|x| builder.import(x, b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let root = builder.call(head, &ids, b)?;
    Ok(builder.freeze(root)?)
}

pub(crate) fn number(value: &str, b: &mut Budget) -> Result<Expr> {
    let mut builder = Builder::new()?;
    let root = builder.number(value, b)?;
    Ok(builder.freeze(root)?)
}

pub(crate) fn defined(x: &Expr, b: &mut Budget) -> Result<Expr> {
    let mut builder = Builder::new()?;
    let item = builder.import(x, b)?;
    let reals = builder.symbol(Namespace::System, op::REALS, b)?;
    let root = builder.call(op::IN, &[item, reals], b)?;
    Ok(builder.freeze(root)?)
}

pub(crate) fn zero_test(x: &Expr, cmp: &str, b: &mut Budget) -> Result<Expr> {
    call(cmp, &[x, &number("0", b)?], b)
}

/// Combine conditions in a balanced tree so wide case splits do not
/// introduce artificial depth linear in the number of cases.
pub(crate) fn fold(op: &str, terms: &[Expr], b: &mut Budget) -> Result<Expr> {
    match terms {
        [] => Err(Error::Invalid("expected at least one operand")),
        [one] => Ok(one.clone()),
        _ => {
            let (left, right) = terms.split_at(terms.len() / 2);
            let a = fold(op, left, b)?;
            let d = fold(op, right, b)?;
            call(op, &[&a, &d], b)
        }
    }
}

pub(crate) fn relation(expr: &Expr) -> Result<Option<(&str, Expr, Expr)>> {
    if let Some((cmp, [left, right])) = expr.system_call(expr.root())
        && op::is_relation(cmp)
        && cmp != op::IN
    {
        Ok(Some((cmp, expr.at(*left)?, expr.at(*right)?)))
    } else {
        Ok(None)
    }
}

pub(crate) fn reverse(relation: &str) -> &str {
    match relation {
        op::LT => op::GT,
        op::GT => op::LT,
        op::LE => op::GE,
        op::GE => op::LE,
        other => other,
    }
}
