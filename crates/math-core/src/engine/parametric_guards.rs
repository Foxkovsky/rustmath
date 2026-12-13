//! Branch-condition simplification and domain-guard specialization.

use std::collections::BTreeMap;

use crate::ast::{Condition, Constraint, Expr, Guard, MathConst, RelOp, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::parametric_helpers::substitute_into;

/// Specializes global domain guards under one branch's constant bindings.
pub(super) fn specialize_guards(
    guards: &[Constraint],
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Result<Option<Vec<Constraint>>, Unsupported> {
    let mut specialized = Vec::new();
    for guard in guards {
        let simplified = match simplify_constraint(guard, bindings) {
            Ok(value) => value,
            Err(Unsupported::OutOfScope(reason))
                if !reason.contains("budget") && !reason.contains("exceeded") =>
            {
                // An undefined guard makes this branch infeasible, not the whole solve.
                return Ok(None);
            }
            Err(error) => return Err(error),
        };
        match constraint_truth(&simplified) {
            Some(false) => return Ok(None),
            Some(true) => continue,
            None => specialized.push(simplified),
        }
    }
    Ok(Some(specialized))
}

/// Drops guards implied by the specialized domain; `None` means infeasible.
pub(super) fn prune_condition(
    condition: &Condition,
    specialized: &[Constraint],
) -> Option<Condition> {
    let mut kept = Vec::new();
    for guard in condition.guards() {
        if guard_contradicts(guard, specialized) {
            return None;
        }
        if !guard_implied(guard, specialized) {
            kept.push(guard.clone());
        }
    }
    Some(Condition::from_guards(kept))
}

fn simplify_constraint(
    constraint: &Constraint,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Result<Constraint, Unsupported> {
    let simplified = |expr: &Expr| -> Result<Expr, Unsupported> {
        let substituted = substitute_into(expr, bindings);
        crate::canon::canon(&substituted)
    };
    Ok(match constraint {
        Constraint::NonZero(expr) => Constraint::NonZero(simplified(expr)?),
        Constraint::NonNegative(expr) => Constraint::NonNegative(simplified(expr)?),
        Constraint::Positive(expr) => Constraint::Positive(simplified(expr)?),
        Constraint::Negative(expr) => Constraint::Negative(simplified(expr)?),
        Constraint::Zero(expr) => Constraint::Zero(simplified(expr)?),
    })
}

fn guard_implied(guard: &Guard, constraints: &[Constraint]) -> bool {
    if guard.op() == RelOp::Neq && expr_provably_nonzero(guard.lhs(), constraints) {
        return true;
    }
    constraints
        .iter()
        .any(|constraint| match (guard.op(), constraint) {
            (RelOp::Eq, Constraint::Zero(expr))
            | (RelOp::Neq, Constraint::NonZero(expr))
            | (RelOp::Gt, Constraint::Positive(expr))
            | (RelOp::Lt, Constraint::Negative(expr)) => same_expr(guard.lhs(), expr),
            (RelOp::Ge, Constraint::Positive(expr) | Constraint::NonNegative(expr)) => {
                same_expr(guard.lhs(), expr)
            }
            _ => false,
        })
}

fn guard_contradicts(guard: &Guard, constraints: &[Constraint]) -> bool {
    if guard.op() == RelOp::Eq && expr_provably_nonzero(guard.lhs(), constraints) {
        return true;
    }
    constraints
        .iter()
        .any(|constraint| match (guard.op(), constraint) {
            (RelOp::Eq, Constraint::NonZero(expr))
            | (RelOp::Neq, Constraint::Zero(expr))
            | (RelOp::Gt, Constraint::Negative(expr) | Constraint::Zero(expr))
            | (RelOp::Ge, Constraint::Negative(expr))
            | (RelOp::Lt, Constraint::NonNegative(expr) | Constraint::Zero(expr))
            | (RelOp::Le, Constraint::Positive(expr)) => same_expr(guard.lhs(), expr),
            _ => false,
        })
}

pub(super) fn expr_provably_nonzero(expr: &Expr, constraints: &[Constraint]) -> bool {
    let listed = constraints.iter().any(
        |constraint| matches!(constraint, Constraint::NonZero(known) if same_expr(expr, known)),
    );
    if listed {
        return true;
    }
    match expr {
        Expr::Int(value) => !value.is_zero(),
        Expr::Rat(value) => !value.is_zero(),
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Mul(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| expr_provably_nonzero(item, constraints))
        }
        Expr::Pow(base, exponent) => {
            matches!(exponent.as_ref(), Expr::Int(value) if !value.is_zero())
                && expr_provably_nonzero(base, constraints)
        }
        _ => false,
    }
}

fn same_expr(left: &Expr, right: &Expr) -> bool {
    match (MultiPoly::from_expr(left), MultiPoly::from_expr(right)) {
        (Ok(Some(left)), Ok(Some(right))) => left == right,
        _ => left == right,
    }
}

fn constraint_truth(constraint: &Constraint) -> Option<bool> {
    let expr = match constraint {
        Constraint::NonZero(expr)
        | Constraint::NonNegative(expr)
        | Constraint::Positive(expr)
        | Constraint::Negative(expr)
        | Constraint::Zero(expr) => expr,
    };
    let value = super::steps_m1_arith::numeric(expr)?;
    Some(match constraint {
        Constraint::NonZero(_) => !value.is_zero(),
        Constraint::NonNegative(_) => !value.is_negative(),
        Constraint::Positive(_) => value.is_positive(),
        Constraint::Negative(_) => value.is_negative(),
        Constraint::Zero(_) => value.is_zero(),
    })
}
