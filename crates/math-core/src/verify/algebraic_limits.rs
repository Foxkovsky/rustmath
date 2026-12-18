//! Certified exponential scaling at infinity.
use super::{exact_eval, limit_infinity};
use crate::ast::{Expr, SymbolId};
use crate::num::Rat;
use std::collections::BTreeMap;

// For positive bases the cross products are finite sums c*a^x. Equal bases combine exactly.
pub(super) fn scaled_exponentials(lhs: &Expr, rhs: &Expr, var: &SymbolId) -> Option<bool> {
    let (a, b) = limit_infinity::split_quotient(lhs)?;
    let (c, d) = limit_infinity::split_quotient(rhs)?;
    let product = |x: Expr, y: Expr| -> Option<_> {
        let mut terms = BTreeMap::<Rat, Rat>::new();
        for (r, v) in expand(&Expr::mul(vec![x, y]), var, 0)? {
            let sum = terms.entry(r).or_insert_with(Rat::zero);
            *sum = sum.checked_add(&v).ok()?;
        }
        terms.retain(|_, v| !v.is_zero());
        Some(terms)
    };
    Some(product(a, d)? == product(b, c)?)
}

fn expand(e: &Expr, var: &SymbolId, depth: usize) -> Option<Vec<(Rat, Rat)>> {
    if depth > 16 {
        return None;
    }
    if let Some(q) = exact_eval::as_rat(e) {
        return Some(vec![(Rat::one(), q)]);
    }
    match e {
        Expr::Pow(b, k) if **k == Expr::Symbol(var.clone()) => Some(vec![(
            exact_eval::constant_rational(b).filter(Rat::is_positive)?,
            Rat::one(),
        )]),
        Expr::Pow(b, k) if **k == Expr::int(1) => expand(b, var, depth + 1),
        Expr::Add(items) | Expr::Mul(items) => {
            let sum = matches!(e, Expr::Add(_));
            let mut out = if sum {
                vec![]
            } else {
                vec![(Rat::one(), Rat::one())]
            };
            for item in items {
                let sub = expand(item, var, depth + 1)?;
                if sum {
                    out.extend(sub);
                } else {
                    if out.len() * sub.len() > 32 {
                        return None;
                    }
                    let mut next = vec![];
                    for (a, b) in out {
                        for (x, y) in &sub {
                            next.push((a.checked_mul(x).ok()?, b.checked_mul(y).ok()?));
                        }
                    }
                    out = next;
                }
                if out.len() > 32 {
                    return None;
                }
            }
            Some(out)
        }
        _ => None,
    }
}

// For small real t, log(cos t) = O(t²). Thus g log(cos t) tends to zero if g t² does.
pub(super) fn cosine_power(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
    domain: &crate::ast::Domain,
) -> bool {
    if domain.base_set != crate::ast::BaseSet::Real || claimed != &Expr::int(1) {
        return false;
    }
    let Expr::Pow(base, g) = body else {
        return false;
    };
    let Expr::Func(crate::ast::FuncKind::Cos, args) = base.as_ref() else {
        return false;
    };
    let [t] = args.as_slice() else { return false };
    let tends_to_zero = |v: &Expr| {
        limit_infinity::finite_rational_at_infinity(v, var, point).is_some_and(|r| r.is_zero())
    };
    tends_to_zero(t)
        && tends_to_zero(&Expr::mul(vec![
            (**g).clone(),
            Expr::pow(t.clone(), Expr::int(2)),
        ]))
}
