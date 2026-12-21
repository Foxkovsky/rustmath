//! Exact 1D real-line partition completeness checker for single-parameter linear guards.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Guard, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

fn parse_linear_guard(g: &Guard) -> Option<(SymbolId, RelOp, Rat)> {
    let syms = g.lhs().free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let s = syms.into_iter().next()?;
    let uni = UniPoly::from_expr(g.lhs(), &s).ok().flatten()?;
    if uni.degree() != Some(1) {
        return None;
    }
    let a = uni.coeff(1);
    let root = uni.coeff(0).neg_val().checked_div(&a).ok()?;
    let op = if a.is_negative() {
        match g.op() {
            RelOp::Lt => RelOp::Gt,
            RelOp::Gt => RelOp::Lt,
            RelOp::Le => RelOp::Ge,
            RelOp::Ge => RelOp::Le,
            other => other,
        }
    } else {
        g.op()
    };
    Some((s, op, root))
}

fn guard_holds(op: RelOp, x: &Rat, r: &Rat) -> bool {
    match op {
        RelOp::Eq => x == r,
        RelOp::Neq => x != r,
        RelOp::Lt => x < r,
        RelOp::Le => x <= r,
        RelOp::Gt => x > r,
        RelOp::Ge => x >= r,
    }
}

/// Returns true when every guard across `conditions` is linear in one shared
/// parameter and the union of branch conditions covers every point of `R`.
pub(super) fn linear_1d_complete(conditions: &[BTreeSet<Guard>]) -> bool {
    if conditions.is_empty() {
        return false;
    }
    let mut sym: Option<SymbolId> = None;
    let mut parsed: Vec<Vec<(RelOp, Rat)>> = Vec::with_capacity(conditions.len());
    let mut pts: Vec<Rat> = Vec::new();
    for cond in conditions {
        let mut branch = Vec::with_capacity(cond.len());
        for g in cond {
            let Some((s, op, root)) = parse_linear_guard(g) else {
                return false;
            };
            if sym.as_ref().is_some_and(|prev| prev != &s) {
                return false;
            }
            sym = Some(s);
            pts.push(root.clone());
            branch.push((op, root));
        }
        parsed.push(branch);
    }
    if pts.is_empty() || pts.len() > 32 {
        return false;
    }
    pts.sort();
    pts.dedup();
    let two = Rat::from_i64(2);
    let Ok(first_lo) = pts[0].checked_sub(&Rat::one()) else {
        return false;
    };
    let Ok(last_hi) = pts[pts.len() - 1].checked_add(&Rat::one()) else {
        return false;
    };
    let mut samples = Vec::with_capacity(2 * pts.len() + 1);
    samples.push(first_lo);
    for (i, p) in pts.iter().enumerate() {
        samples.push(p.clone());
        if let Some(next) = pts.get(i + 1)
            && let Ok(mid) = p.checked_add(next).and_then(|s| s.checked_div(&two))
        {
            samples.push(mid);
        }
    }
    samples.push(last_hi);
    samples.iter().all(|x| {
        parsed
            .iter()
            .any(|b| b.iter().all(|(op, r)| guard_holds(*op, x, r)))
    })
}
