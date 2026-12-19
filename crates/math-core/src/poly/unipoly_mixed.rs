//! Strict syntax for a polynomial times an exponential and for sums of increasing powers.
use super::{UniPoly as P, rational};
use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;

pub(crate) enum Mixed {
    /// A(x)b^x + B(x) = 0.
    Product(P, P, Rat),
    /// x + log10(1+b^x) = log10(c).
    Sum(Rat, Rat),
}

fn log10(e: &Expr) -> Option<&Expr> {
    let Expr::Func(FuncKind::Log10, args) = e else {
        return None;
    };
    let [a] = args.as_slice() else { return None };
    Some(a)
}

fn pair(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Add(items) = e else { return None };
    let [a, b] = items.as_slice() else {
        return None;
    };
    Some((a, b))
}

fn sum(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Mixed> {
    let (a, b) = pair(l)?;
    let (one, power) = pair(log10(b)?)?;
    let Expr::Pow(base, exp) = power else {
        return None;
    };
    let (base, target) = (rational(base)?, rational(log10(r)?)?);
    (*a == Expr::Symbol(x.clone())
        && **exp == *a
        && *one == Expr::int(1)
        && base > Rat::one()
        && target.is_positive())
    .then_some(Mixed::Sum(base, target))
}

fn product(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Mixed> {
    let (term, k) = pair(l)?;
    let (p, shifted) = pair(r)?;
    let Expr::Mul(items) = term else { return None };
    let [factor, Expr::Pow(base, exp)] = items.as_slice() else {
        return None;
    };
    let Expr::Pow(b, t) = shifted else {
        return None;
    };
    let (v, offset) = pair(t)?;
    if b != base || **exp != Expr::Symbol(x.clone()) || v != exp.as_ref() {
        return None;
    }
    let base = rational(base)?;
    let Expr::Int(i) = offset else { return None };
    let s = i.to_i64().filter(|s| (-16..=16).contains(s))?;
    if base <= Rat::one() {
        return None;
    }
    let a = P::from_expr(factor, x)
        .ok()??
        .checked_sub(&P::constant(base.checked_pow(s as i32).ok()?))
        .ok()?;
    let b = P::constant(rational(k)?)
        .checked_sub(&P::from_expr(p, x).ok()??)
        .ok()?;
    (a.degree()? <= 2 && b.degree()? <= 2).then_some(Mixed::Product(a, b, base))
}

pub(crate) fn parse(e: &Expr, x: &SymbolId) -> Option<Mixed> {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return None;
    };
    if e.node_count() > 64 || super::coordinate::needs_zero_power_guard(e) {
        return None;
    }
    sum(l, r, x).or_else(|| product(l, r, x))
}
