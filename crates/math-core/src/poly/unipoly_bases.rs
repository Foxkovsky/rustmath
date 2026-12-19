//! Exact syntax for comparisons whose orientation depends on a base or logarithm.
use super::{P, literal, poly};
use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;

pub(crate) enum Comparison {
    Log(P, P, u32),
    Power(P, P),
    LogPower(P, Rat),
    Reciprocal(P, Rat, i32),
    Shifted(Rat, i32),
}

pub(super) fn parse(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Comparison> {
    if let Expr::Pow(b, k) = l {
        if let Expr::Pow(c, m) = r
            && b == c
            && **b == Expr::Symbol(x.clone())
            && k.free_symbols().contains(x)
        {
            let diff = poly(k, x)?.checked_sub(&poly(m, x)?).ok()?;
            if !diff.is_zero() {
                return Some(Comparison::Power(poly(b, x)?, diff));
            }
        }
        if let Expr::Func(FuncKind::Log10, args) = k.as_ref()
            && let [arg] = args.as_slice()
            && *r == Expr::int(1)
        {
            let b = literal(b)?;
            return (b.is_positive() && !b.is_one())
                .then_some(Comparison::LogPower(poly(arg, x)?, b));
        }
    }
    let Expr::Func(FuncKind::Log, args) = l else {
        return None;
    };
    let [a, b] = args.as_slice() else { return None };
    if let Expr::Int(i) = r
        && b.free_symbols().contains(x)
    {
        let n = i.to_i64().filter(|v| (1..=4).contains(v))?;
        return Some(Comparison::Log(poly(a, x)?, poly(b, x)?, n as u32));
    }
    let base = literal(b)?;
    if let Expr::Func(FuncKind::Log, right) = r
        && let [c, d] = right.as_slice()
        && a == d
        && base > Rat::one()
    {
        let target = literal(c)?;
        let k = (1..=5).find(|k| base.checked_pow(k * k).ok().as_ref() == Some(&target))?;
        return Some(Comparison::Reciprocal(poly(a, x)?, base, k));
    }
    shifted(a, base, r, x)
}
fn shifted(a: &Expr, base: Rat, r: &Expr, x: &SymbolId) -> Option<Comparison> {
    let Expr::Add(v) = a else { return None };
    let [Expr::Pow(u, p), minus] = v.as_slice() else {
        return None;
    };
    let u = literal(u)?;
    let line = poly(r, x)?;
    let h = line.coeff(0).neg_val();
    if **p != Expr::Symbol(x.clone())
        || literal(minus)? != Rat::from_i64(-1)
        || !u.checked_mul(&base).ok()?.is_one()
        || u <= Rat::one()
        || line.degree() != Some(1)
        || !line.coeff(1).is_one()
        || !h.is_integer()
    {
        return None;
    }
    Some(Comparison::Shifted(
        u,
        h.numer().to_i64().filter(|v| (-16..=16).contains(v))? as i32,
    ))
}
