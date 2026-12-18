//! A real odd root is bijective. Replace x by t^d to compare guarded rational functions.
use super::{domain_check, domain_check_imply, eval, exact_eval};
use crate::ast::{BaseSet, Domain, Expr, FuncKind, SymbolId};
use std::collections::BTreeSet;

pub(super) fn equivalent(a: &Expr, b: &Expr, domain: &Domain) -> Option<bool> {
    if domain.base_set != BaseSet::Real {
        return None;
    }
    let (x, d) = find(a).or_else(|| find(b))?;
    let mut guards = BTreeSet::new();
    for e in [a, b] {
        domain_check::collect_required(e, BaseSet::Real, &mut guards);
    }
    domain_check_imply::covers_set(domain, &guards).ok()?;
    let lhs = lift(a, x, d, 0)?;
    let rhs = lift(b, x, d, 0)?;
    Some(eval::eval_diff_is_zero(&lhs, &rhs))
}

fn find(e: &Expr) -> Option<(&SymbolId, i64)> {
    match e {
        Expr::Func(FuncKind::Root, args) => {
            let [Expr::Int(n), Expr::Symbol(x)] = args.as_slice() else {
                return None;
            };
            Some((x, n.to_i64().filter(|d| (3..=9).contains(d) && d % 2 == 1)?))
        }
        Expr::Mul(items) | Expr::Add(items) => items.iter().find_map(find),
        Expr::Pow(base, _) => find(base),
        _ => None,
    }
}

fn lift(e: &Expr, x: &SymbolId, d: i64, depth: usize) -> Option<Expr> {
    if depth > 32 {
        return None;
    }
    let t = Expr::Symbol(x.clone());
    let child = |e: &Expr| lift(e, x, d, depth + 1);
    match e {
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        Expr::Symbol(v) if v == x => Some(Expr::pow(t, Expr::int(d))),
        Expr::Mul(items) | Expr::Add(items) => {
            let parts = items.iter().map(child).collect::<Option<_>>()?;
            Some(if matches!(e, Expr::Mul(_)) {
                Expr::mul(parts)
            } else {
                Expr::add(parts)
            })
        }
        Expr::Func(FuncKind::Root, args) if args == &[Expr::int(d), t.clone()] => Some(t),
        Expr::Pow(base, exp) => {
            let r = exact_eval::as_rat(exp)?;
            let n = r
                .numer()
                .to_i64()
                .filter(|n| n.unsigned_abs() <= 12 && *n != 0)?;
            if **base == t && r.denom().to_i64() == Some(d) {
                return Some(Expr::pow(t, Expr::int(n)));
            }
            if !r.is_integer() {
                return None;
            }
            Some(Expr::pow(child(base)?, Expr::int(n)))
        }
        _ => None,
    }
}
