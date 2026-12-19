//! Intersect two oppositely directed affine rays over one real parameter.
use super::{
    Branch, MultiPoly as P, branch, condition, flip, guard, obligation_for, relation,
    substitute_parameters,
};
use crate::ast::{Answer, BaseSet, Bound, Expr, Interval, RelOp, SymbolId};
use crate::canon::canon;

fn endpoint(row: &Expr, x: &SymbolId) -> Option<(RelOp, P)> {
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(row) {
        return None;
    }
    let (op, l, r) = relation(row)?;
    let p = P::from_expr(l)
        .ok()??
        .checked_sub(&P::from_expr(r).ok()??)
        .ok()?;
    if p.degree_in(x) != 1 {
        return None;
    }
    let terms = p.coeffs_in(x);
    let a = terms.get(&1)?.as_constant()?;
    let b = terms.get(&0).cloned().unwrap_or_else(P::zero);
    let root = b.checked_scale(&a.checked_recip().ok()?.neg_val()).ok()?;
    Some((if a.is_negative() { flip(op) } else { op }, root))
}

pub(super) fn intersection(rows: &[Expr], x: &SymbolId) -> Option<Vec<Branch>> {
    let [a, b] = rows else { return None };
    let (mut lo, mut hi) = (endpoint(a, x)?, endpoint(b, x)?);
    if matches!(lo.0, RelOp::Le | RelOp::Lt) {
        std::mem::swap(&mut lo, &mut hi)
    }
    if !matches!(lo.0, RelOp::Ge | RelOp::Gt) || !matches!(hi.0, RelOp::Le | RelOp::Lt) {
        return None;
    }
    let width = hi.1.checked_sub(&lo.1).ok()?;
    let param = width.to_expr().free_symbols().into_iter().next()?;
    if width.degree_in(&param) != 1 || lo.1.degree_in(&param) > 1 || hi.1.degree_in(&param) > 1 {
        return None;
    }
    let mut branches = vec![];
    for sign in [RelOp::Lt, RelOp::Eq, RelOp::Gt] {
        let cond = condition(vec![guard(sign, &width).ok()?]);
        let answer =
            if sign == RelOp::Gt || (sign == RelOp::Eq && lo.0 == RelOp::Ge && hi.0 == RelOp::Le) {
                let bound = |(op, p): &(RelOp, P)| {
                    let e = canon(&substitute_parameters(&p.to_expr(), &cond)).ok()?;
                    Some(if matches!(op, RelOp::Le | RelOp::Ge) {
                        Bound::closed(e)
                    } else {
                        Bound::open(e)
                    })
                };
                Answer::IntervalSet {
                    var: x.clone(),
                    intervals: vec![Interval::new(bound(&lo)?, bound(&hi)?).ok()?],
                }
            } else {
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                }
            };
        let proof = obligation_for(&answer);
        branches.push(branch(cond, answer, proof));
    }
    Some(branches)
}
