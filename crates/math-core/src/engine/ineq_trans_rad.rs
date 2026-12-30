//! Affine-radical (`a*root_n(u) + b OP c`) isolation helper for inequalities.

use crate::ast::{Expr, FuncKind, RelOp};
use crate::canon::canon;
use crate::num::Rat;

/// Isolates `c * root_n(u) + rest OP 0` into `root_n(u) OP' rhs` for nonzero rational `c`.
pub(super) fn affine_single_radical(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(RelOp, u32, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut found: Option<(Rat, u32, Expr)> = None;
    let mut rest = Vec::new();
    for (sign, term) in terms {
        if let Some((coeff, deg, rad)) = scaled_nth_radical(&term) {
            if found.is_some() {
                return None;
            }
            let signed = if sign < 0 { coeff.neg_val() } else { coeff };
            found = Some((signed, deg, rad));
        } else {
            rest.push(if sign < 0 {
                Expr::mul(vec![Expr::int(-1), term])
            } else {
                term
            });
        }
    }
    let (coeff, deg, radicand) = found?;
    if coeff.is_zero() || rest.iter().any(contains_radical_node) {
        return None;
    }
    let neg_rest = if rest.is_empty() {
        Expr::int(0)
    } else {
        Expr::mul(vec![Expr::int(-1), Expr::add(rest)])
    };
    let inv = Rat::one().checked_div(&coeff).ok()?;
    let rhs = canon(&Expr::mul(vec![Expr::Rat(inv), neg_rest])).ok()?;
    let eff_op = op.converse_if(coeff.is_negative());
    Some((eff_op, deg, radicand, rhs))
}

fn scaled_nth_radical(expr: &Expr) -> Option<(Rat, u32, Expr)> {
    if let Some((deg, rad)) = super::ineq_steps::parse_radical_term(expr) {
        return Some((Rat::one(), deg, rad));
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut found: Option<(u32, Expr)> = None;
    for f in factors {
        if let Some(r) = const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some(pair) = super::ineq_steps::parse_radical_term(f)
        {
            found = Some(pair);
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        _ if expr.free_symbols().is_empty() => crate::canon::eval::as_rat(&canon(expr).ok()?),
        _ => None,
    }
}

fn flatten_signed(expr: &Expr, sign: i8, out: &mut Vec<(i8, Expr)>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_signed(item, sign, out);
            }
        }
        other => out.push((sign, other.clone())),
    }
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul(i, out)),
        other => out.push(other),
    }
}

fn contains_radical_node(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
        || expr.any_child(contains_radical_node)
}
