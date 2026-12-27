//! Low-degree polynomial coordinates for sign determination. Keep numerator
//! and denominator separate, including their common factors.

use super::UniPoly as P;
use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
#[path = "unipoly_bases.rs"]
pub(crate) mod bases;
#[path = "unipoly_sign_guards.rs"]
mod guarded;
pub(crate) use guarded::commensurable;

pub(crate) struct Comparison {
    pub value: Coordinates,
    /// Every retained expression must be defined and nonzero.
    pub required: Vec<Coordinates>,
}

/// Coordinates only. Root finding, sorting and interval tests are caller responsibilities.
pub(crate) enum Coordinates {
    Variable(bases::Comparison),
    /// A/B, retaining the denominator even when a factor cancels.
    Ratio(P, P),
    /// sqrt(A/B) - c, c positive.
    Radical(P, P, Rat),
    /// A/sqrt(B) - c, c positive.
    Reciprocal(P, P, Rat),
    /// (sqrt(A) + B)/C compared with zero.
    Sum(P, P, P),
    /// log_b(A/B) - log_b(C/D).
    Pair(P, P, P, P, Rat),
    /// Two polynomials in t = log_b(x) and their use in the comparison.
    Log(P, P, Rat, LogTest),
}

/// A single logarithm of P/Q admits two negative factors. Two separate
/// logarithms require P and Q to be strictly positive individually.
pub(crate) enum LogTest {
    Sign,
    Quotient { base: Rat, threshold: Rat },
    Arguments { base: Rat },
}

use super::rational as literal;

fn fraction(e: &Expr) -> Option<(Expr, Expr)> {
    let terms = match e {
        Expr::Mul(items) => items.as_slice(),
        _ => std::slice::from_ref(e),
    };
    let (mut numerator, mut denominator) = (vec![], vec![]);
    for term in terms {
        if let Expr::Pow(base, k) = term
            && **k == Expr::int(-1)
        {
            denominator.push((**base).clone())
        } else {
            numerator.push(term.clone())
        }
    }
    let product = |v: Vec<Expr>| match v.as_slice() {
        [] => Expr::int(1),
        [a] => a.clone(),
        _ => Expr::mul(v),
    };
    Some((product(numerator), product(denominator)))
}

fn log(e: &Expr) -> Option<(&Expr, Rat)> {
    let Expr::Func(kind, args) = e else {
        return None;
    };
    let (a, b) = match (kind, args.as_slice()) {
        (FuncKind::Log, [a, b]) => (a, literal(b)?),
        (FuncKind::Log10, [a]) => (a, Rat::from_i64(10)),
        _ => return None,
    };
    (b.is_positive() && !b.is_one()).then_some((a, b))
}

fn sqrt(e: &Expr) -> Option<&Expr> {
    let Expr::Func(FuncKind::Sqrt, args) = e else {
        return None;
    };
    let [a] = args.as_slice() else { return None };
    Some(a)
}
fn poly(e: &Expr, x: &SymbolId) -> Option<P> {
    P::from_expr(e, x).ok()?
}
fn radical(l: &Expr, r: &Expr, x: &SymbolId, allow_polynomial: bool) -> Option<Coordinates> {
    let c = literal(r)?;
    if c.is_positive()
        && let Some(inner) = sqrt(l)
    {
        let (a, b) = fraction(inner)?;
        if !allow_polynomial && b == Expr::int(1) {
            return None;
        }
        return Some(Coordinates::Radical(poly(&a, x)?, poly(&b, x)?, c));
    }
    let (n, d) = fraction(l)?;
    if c.is_positive() {
        return Some(Coordinates::Reciprocal(
            poly(&n, x)?,
            poly(sqrt(&d)?, x)?,
            c,
        ));
    }
    if !c.is_zero() {
        return None;
    }
    let Expr::Add(items) = n else { return None };
    let [a, b] = items.as_slice() else {
        return None;
    };
    let (root, other) = if let Some(inner) = sqrt(a) {
        (inner, b)
    } else {
        (sqrt(b)?, a)
    };
    Some(Coordinates::Sum(
        poly(root, x)?,
        poly(other, x)?,
        poly(&d, x)?,
    ))
}

// A substitution is allowed only if every occurrence of x is inside a compatible log.
fn substitute(e: &Expr, x: &SymbolId, b: &Rat) -> Option<Expr> {
    if let Some((arg, base)) = log(e) {
        if arg != &Expr::Symbol(x.clone()) {
            return None;
        }
        let k = (1..=12).find(|&k| b.checked_pow(k).ok().as_ref() == Some(&base))?;
        return Some(Expr::mul(vec![Expr::rat(1, i64::from(k)), arg.clone()]));
    }
    let map = |items: &[Expr]| {
        items
            .iter()
            .map(|v| substitute(v, x, b))
            .collect::<Option<Vec<_>>>()
    };
    match e {
        Expr::Add(v) => Some(Expr::add(map(v)?)),
        Expr::Mul(v) => Some(Expr::mul(map(v)?)),
        Expr::Pow(a, k) if **k == Expr::int(2) => {
            Some(Expr::pow(substitute(a, x, b)?, Expr::int(2)))
        }
        _ => Some(Expr::Rat(literal(e)?)),
    }
}
fn bases(e: &Expr, v: &mut Vec<Rat>) {
    if let Some((_, b)) = log(e) {
        if !v.contains(&b) {
            v.push(b)
        }
    } else if let Expr::Mul(items) | Expr::Add(items) = e {
        for i in items {
            bases(i, v)
        }
    } else if let Expr::Pow(a, _) = e {
        bases(a, v)
    }
}
fn in_log_coordinate(
    l: &Expr,
    r: &Expr,
    convert: impl Fn(&Rat) -> Option<(P, P)>,
) -> Option<(P, P, Rat)> {
    let mut candidates = vec![];
    bases(l, &mut candidates);
    bases(r, &mut candidates);
    candidates.into_iter().take(4).find_map(|radix| {
        let (p, q) = convert(&radix)?;
        (p.degree().unwrap_or(0) <= 2 && q.degree().unwrap_or(0) <= 2).then_some((p, q, radix))
    })
}

fn log_polys(l: &Expr, r: &Expr, x: &SymbolId) -> Option<(P, P, Rat)> {
    let (a, b) = fraction(l)?;
    let (c, d) = fraction(r)?;
    in_log_coordinate(l, r, |radix| {
        let p = |e: &Expr| poly(&substitute(e, x, radix)?, x);
        let top = p(&a)?
            .checked_mul(&p(&d)?)
            .ok()?
            .checked_sub(&p(&b)?.checked_mul(&p(&c)?).ok()?)
            .ok()?;
        let bottom = p(&b)?.checked_mul(&p(&d)?).ok()?;
        (!bottom.is_zero()).then_some((top, bottom))
    })
}

fn absolute(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Coordinates> {
    fn inner(e: &Expr) -> Option<&Expr> {
        let Expr::Func(FuncKind::Abs, args) = e else {
            return None;
        };
        let [v] = args.as_slice() else { return None };
        Some(v)
    }
    let (a, b) = if let Some(v) = inner(l) {
        fraction(v)?
    } else {
        let (u, v) = fraction(l)?;
        (inner(&u)?.clone(), inner(&v)?.clone())
    };
    let (p, q) = fraction(r)?;
    let (a, b, p, q) = (poly(&a, x)?, poly(&b, x)?, poly(&p, x)?, poly(&q, x)?);
    if q.is_zero()
        || p.is_zero()
        || !(b == q || b == q.checked_neg().ok()?)
        || !(a == p || a == p.checked_neg().ok()?)
    {
        return None;
    }
    Some(Coordinates::Ratio(p, q))
}

pub(crate) fn coordinates(e: &Expr, x: &SymbolId) -> Option<(RelOp, Comparison)> {
    if e.node_count() > 96 || e.depth() > 18 {
        return None;
    }
    if super::coordinate::needs_zero_power_guard(e) {
        return guarded::comparison(e, x);
    }
    let (op, value) = ordinary(e, x)?;
    Some((
        op,
        Comparison {
            value,
            required: vec![],
        },
    ))
}

fn log_pair(arg: &Expr, other: &Expr, base: Rat, x: &SymbolId) -> Option<Coordinates> {
    let (a, d) = fraction(arg)?;
    let (u, v) = fraction(other)?;
    if d == Expr::int(1) && v == Expr::int(1) {
        let (p, q, inner) = in_log_coordinate(arg, other, |t| {
            Some((
                poly(&substitute(arg, x, t)?, x)?,
                poly(&substitute(other, x, t)?, x)?,
            ))
        })?;
        return Some(Coordinates::Log(p, q, inner, LogTest::Arguments { base }));
    }
    Some(Coordinates::Pair(
        poly(&a, x)?,
        poly(&d, x)?,
        poly(&u, x)?,
        poly(&v, x)?,
        base,
    ))
}

fn ordinary(e: &Expr, x: &SymbolId) -> Option<(RelOp, Coordinates)> {
    let Expr::Rel(op, l, r) = e else { return None };
    if *op == RelOp::Eq {
        return Some((RelOp::Ge, absolute(l, r, x).or_else(|| absolute(r, l, x))?));
    }
    if *op == RelOp::Neq {
        return None;
    }
    if let Some(c) = bases::parse(l, r, x) {
        return Some((*op, Coordinates::Variable(c)));
    }
    if let Some(form) = radical(l, r, x, false) {
        return Some((*op, form));
    }
    if let Some((arg, b)) = log(l) {
        if let Some((other, c)) = log(r)
            && b == c
        {
            return Some((*op, log_pair(arg, other, b, x)?));
        }
        let k = literal(r)?;
        if !k.is_integer() {
            return None;
        }
        let exponent = i32::try_from(k.numer().to_i64()?)
            .ok()
            .filter(|n| (-12..=12).contains(n))?;
        let (p, q, base) = log_polys(arg, &Expr::int(0), x)?;
        return Some((
            *op,
            Coordinates::Log(
                p,
                q,
                base,
                LogTest::Quotient {
                    threshold: b.checked_pow(exponent).ok()?,
                    base: b,
                },
            ),
        ));
    }
    let (p, q, base) = log_polys(l, r, x)?;
    if p.degree()? < 2 && q.degree()? == 0 {
        return None;
    }
    Some((*op, Coordinates::Log(p, q, base, LogTest::Sign)))
}
