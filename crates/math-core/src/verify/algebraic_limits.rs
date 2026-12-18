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
    if product(b.clone(), d.clone())?.is_empty() {
        return Some(false);
    }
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
    if !point.is_pos_infinity() && !point.is_neg_infinity() {
        return false;
    }
    let tends_to_zero = |v: &Expr| {
        super::rational_eval::univariate_fraction(v, &Expr::int(0), var)
            .is_some_and(|(n, d)| !d.is_zero() && n.degree() < d.degree())
    };
    tends_to_zero(t)
        && tends_to_zero(&Expr::mul(vec![
            (**g).clone(),
            Expr::pow(t.clone(), Expr::int(2)),
        ]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Domain, FuncKind, MathConst};
    #[test]
    fn vanishing_exponential_denominator_is_not_a_certificate() {
        let x = SymbolId::new("x");
        let u = Expr::pow(Expr::int(2), Expr::Symbol(x.clone()));
        let zero = Expr::add(vec![u.clone(), Expr::mul(vec![Expr::int(-1), u])]);
        let ratio = Expr::mul(vec![Expr::int(0), Expr::pow(zero, Expr::int(-1))]);
        assert_ne!(scaled_exponentials(&ratio, &Expr::int(7), &x), Some(true));
    }
    #[test]
    fn cosine_power_requires_a_proven_small_exponent_product() {
        let var = SymbolId::new("x");
        let x = Expr::Symbol(var.clone());
        let plus = Expr::add(vec![x.clone(), Expr::int(1)]);
        let shift = Expr::mul(vec![
            Expr::int(3),
            x.clone(),
            Expr::ln(plus.clone()),
            Expr::pow(plus, Expr::int(-1)),
        ]);
        let exp = |v| Expr::pow(Expr::Const(MathConst::E), v);
        let growing = Expr::mul(vec![
            exp(Expr::add(vec![x.clone(), shift])),
            exp(Expr::mul(vec![Expr::int(-1), x.clone()])),
        ]);
        let cosine = Expr::func(FuncKind::Cos, vec![Expr::pow(x.clone(), Expr::int(-1))]);
        let zero = Expr::add(vec![x.clone(), Expr::mul(vec![Expr::int(-1), x.clone()])]);
        let undefined = Expr::pow(zero, Expr::int(-1));
        let hidden = |n| {
            Expr::add(vec![
                Expr::int(1),
                Expr::pow(undefined.clone(), Expr::int(n)),
            ])
        };
        for g in [Expr::pow(x, Expr::int(2)), growing, hidden(-1), hidden(0)] {
            let body = Expr::pow(cosine.clone(), g);
            assert!(!cosine_power(
                &body,
                &var,
                &Expr::infinity(),
                &Expr::int(1),
                &Domain::real()
            ));
        }
    }
}
