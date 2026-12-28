//! Strict syntax for low-degree equations in a radical or logarithmic coordinate.
use super::UniPoly as P;
use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;

#[path = "unipoly_common.rs"]
pub(crate) mod common;
#[path = "unipoly_log.rs"]
mod logs;
#[path = "unipoly_zero.rs"]
pub(crate) mod zero;

pub(crate) enum Shape {
    /// P(x)^(m/n) = rhs, with m nonzero and the fraction reduced.
    FracPower {
        p: P,
        m: i64,
        n: i32,
        /// A reciprocal equated to zero has no possible finite level.
        rhs: Option<Rat>,
    },
    /// a x^(2n) + b x^n + c = 0.
    Power(i64, Rat, Rat, Rat),
    Common(common::Coordinate),
    /// |P(|x|)| = c, c positive.
    Nested(P, Rat),
    /// sqrt(A) + sqrt(B) = sqrt(C).
    Triple(P, P, P),
    /// a t + b/t + c = 0, t = root_n(P/Q).
    Reciprocal {
        atom: Expr,
        n: u32,
        p: P,
        q: P,
        a: Rat,
        b: Rat,
        c: Rat,
    },
    /// sqrt(P/Q) + U/Q = c.
    Offset {
        atom: Expr,
        p: P,
        q: P,
        u: P,
        c: Rat,
    },
    /// log_D(P + k sqrt(D)) = 1/2.
    Variable(P, Rat, P),
    /// Polynomial in log_b(P), where P is affine.
    Log {
        atom: Expr,
        base: Rat,
        argument: P,
        excluded: Vec<P>,
        polynomial: P,
    },
}

use super::rational;

fn fraction(e: &Expr, x: &SymbolId) -> Option<(P, P)> {
    let mut a = P::one();
    let mut b = P::one();
    let terms = match e {
        Expr::Mul(v) => v.as_slice(),
        _ => std::slice::from_ref(e),
    };
    for t in terms {
        if let Expr::Pow(base, k) = t
            && **k == Expr::int(-1)
        {
            b = b.checked_mul(&P::from_expr(base, x).ok()??).ok()?;
        } else {
            a = a.checked_mul(&P::from_expr(t, x).ok()??).ok()?
        }
    }
    (!b.is_zero()).then_some((a, b))
}

fn frac_power(e: &Expr) -> Option<(i64, i32, &Expr)> {
    let (m, n, base) = match e {
        Expr::Pow(base, exponent) => {
            let r = rational(exponent)?;
            (r.numer().to_i64()?, r.denom().to_i64()?, base.as_ref())
        }
        Expr::Func(FuncKind::Root, args) => {
            let [Expr::Int(i), base] = args.as_slice() else {
                return None;
            };
            (1, i.to_i64()?, base)
        }
        _ => return None,
    };
    (m != 0 && u32::try_from(m.unsigned_abs()).is_ok() && n >= 2 && (m != 1 || n > 2)).then_some((
        m,
        i32::try_from(n).ok()?,
        base,
    ))
}

fn root(e: &Expr) -> Option<(u32, &Expr)> {
    if let Expr::Pow(base, exponent) = e {
        let r = rational(exponent)?;
        let n = r.denom().to_i64()?;
        return (r.numer().is_one() && (2..=15).contains(&n)).then_some((n as u32, base));
    }
    let Expr::Func(kind, args) = e else {
        return None;
    };
    match (kind, args.as_slice()) {
        (FuncKind::Sqrt, [r]) => Some((2, r)),
        (FuncKind::Root, [Expr::Int(i), r]) => {
            let n = i.to_i64().filter(|n| (2..=15).contains(n))?;
            Some((n as u32, r))
        }
        _ => None,
    }
}

fn collect<'a>(
    e: &'a Expr,
    sign: Rat,
    v: &mut Vec<(Rat, &'a Expr, bool)>,
    constant: &mut Rat,
) -> Option<()> {
    if let Expr::Add(items) = e {
        for item in items {
            collect(item, sign.clone(), v, constant)?
        }
        return Some(());
    }
    let mut k = sign;
    let mut atom = None;
    let terms = match e {
        Expr::Mul(items) => items.as_slice(),
        _ => std::slice::from_ref(e),
    };
    for t in terms {
        if let Some(value) = rational(t) {
            k = k.checked_mul(&value).ok()?
        } else if atom.replace(t).is_some() {
            return None;
        }
    }
    if let Some(t) = atom {
        if matches!(t, Expr::Mul(_)) {
            return collect(t, k, v, constant);
        }
        if k.is_zero() {
            return None;
        }
        if let Expr::Pow(base, exp) = t
            && rational(exp) == Some(Rat::from_i64(-1))
        {
            v.push((k, base.as_ref(), true));
        } else {
            v.push((k, t, false));
        }
    } else {
        *constant = constant.checked_add(&k).ok()?
    }
    Some(())
}

fn triple(terms: &[(Rat, &Expr, bool)], x: &SymbolId) -> Option<Shape> {
    let mut pos = vec![];
    let mut neg = vec![];
    for (a, e, inv) in terms {
        let (2, r) = root(e)? else { return None };
        if *inv {
            return None;
        }
        let p = P::from_expr(r, x)
            .ok()??
            .checked_scale(&a.checked_pow(2).ok()?)
            .ok()?;
        if a.is_positive() {
            pos.push(p)
        } else {
            neg.push(p)
        }
    }
    if neg.len() == 2 {
        std::mem::swap(&mut pos, &mut neg)
    }
    if pos.len() != 2 || neg.len() != 1 {
        return None;
    }
    Some(Shape::Triple(pos.pop()?, pos.pop()?, neg.pop()?))
}

fn offset_shape(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    let Expr::Add(v) = l else {
        return None;
    };
    let [first, second] = v.as_slice() else {
        return None;
    };
    let (2, inner) = root(first)? else {
        return None;
    };
    let (u, w) = fraction(second, x)?;
    let (p, q) = fraction(inner, x)?;
    (q == w && q.degree()? == 1 && p.degree()? <= 1 && u.degree()? == 0).then(|| Shape::Offset {
        atom: first.clone(),
        p,
        q,
        u,
        c: rational(r).unwrap_or_else(Rat::zero),
    })
}

fn radical(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    if rational(r).is_some()
        && let Some(shape) = offset_shape(l, r, x)
    {
        return Some(shape);
    }
    let mut terms = vec![];
    let mut c = Rat::zero();
    collect(l, Rat::one(), &mut terms, &mut c)?;
    collect(r, Rat::from_i64(-1), &mut terms, &mut c)?;
    if terms.len() == 3 && c.is_zero() {
        return triple(&terms, x);
    }
    terms.sort_by_key(|t| t.2);
    if let [(a, atom, inverse)] = terms.as_slice()
        && let Some((m, n, base)) = frac_power(atom)
        && let Some((p, q)) = fraction(base, x)
        && q == P::one()
        && p.degree()? > 0
    {
        // Invert the requested value, never the original exponent.
        // In particular 1/(P^(-m/n)) cannot be zero at P=0.
        let rhs = match (*inverse, c.is_zero()) {
            (true, true) => None,
            (true, false) => Some(a.neg_val().checked_div(&c).ok()?),
            (false, _) => Some(c.neg_val().checked_div(a).ok()?),
        };
        return Some(Shape::FracPower { p, m, n, rhs });
    }
    let (a, atom, false) = terms.first()?.clone() else {
        return None;
    };
    if let [(a, u, false), (b, v, false)] = terms.as_slice()
        && let (Expr::Pow(x1, m), Expr::Pow(x2, n)) = (*u, *v)
        && **x1 == Expr::Symbol(x.clone())
        && x1 == x2
        && let (Expr::Int(m), Expr::Int(n)) = (m.as_ref(), n.as_ref())
        && !c.is_zero()
    {
        return power_pair(m.to_i64()?, n.to_i64()?, a, b, c);
    }
    let (n, rad) = root(atom)?;
    let (p, q) = fraction(rad, x)?;
    let [_, (b, other, true)] = terms.as_slice() else {
        return None;
    };
    if atom != *other || p.degree()? > 2 || q.degree()? > 2 {
        return None;
    }
    Some(Shape::Reciprocal {
        atom: atom.clone(),
        p,
        q,
        n,
        a,
        b: b.clone(),
        c,
    })
}

fn power_pair(m: i64, n: i64, a: &Rat, b: &Rat, c: Rat) -> Option<Shape> {
    let (k, l, a, b) = if m > n { (n, m, a, b) } else { (m, n, b, a) };
    if !(3..=12).contains(&k) || l != 2 * k {
        return None;
    }
    let four_ac = a
        .checked_mul(&c)
        .ok()?
        .checked_mul(&Rat::from_i64(4))
        .ok()?;
    (b.checked_pow(2).ok()? > four_ac).then(|| Shape::Power(k, a.clone(), b.clone(), c))
}

// Polynomial extraction replaces u^0 by 1, dropping the guard u != 0.
pub(crate) fn needs_zero_power_guard(e: &Expr) -> bool {
    matches!(e, Expr::Pow(base, k) if rational(k).is_some_and(|n| n.is_zero())
        && rational(base).is_none_or(|n| n.is_zero()))
        || e.any_child(needs_zero_power_guard)
}

pub(crate) fn parse(e: &Expr, x: &SymbolId) -> Option<Shape> {
    let shape = extract(e, x)?;
    (!needs_zero_power_guard(e) || guarded(&shape)).then_some(shape)
}

pub(crate) fn loses_zero_power_guard(e: &Expr, x: &SymbolId) -> bool {
    needs_zero_power_guard(e) && extract(e, x).is_some_and(|s| !guarded(&s))
}

fn guarded(shape: &Shape) -> bool {
    matches!(shape, Shape::Log { excluded, .. } if !excluded.is_empty())
}

fn nested(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    fn rewrite(e: &Expr, x: &Expr) -> Option<Expr> {
        let parts = |items: &[Expr]| {
            items
                .iter()
                .map(|v| rewrite(v, x))
                .collect::<Option<Vec<_>>>()
        };
        match e {
            Expr::Func(FuncKind::Abs, args) if args.as_slice() == std::slice::from_ref(x) => {
                Some(x.clone())
            }
            Expr::Pow(base, k) if base.as_ref() == x && **k == Expr::int(2) => Some(e.clone()),
            Expr::Mul(items) => Some(Expr::mul(parts(items)?)),
            Expr::Add(items) => Some(Expr::add(parts(items)?)),
            _ => rational(e).map(|_| e.clone()),
        }
    }
    let Expr::Func(FuncKind::Abs, args) = l else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let p = P::from_expr(&rewrite(inner, &Expr::Symbol(x.clone()))?, x).ok()??;
    let c = rational(r)?;
    (p.degree() == Some(2) && !p.coeff(1).is_zero() && c.is_positive())
        .then_some(Shape::Nested(p, c))
}

fn extract(e: &Expr, x: &SymbolId) -> Option<Shape> {
    if e.node_count() > 96 || e.depth() > 18 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return None;
    };
    radical(a, b, x)
        .or_else(|| nested(a, b, x))
        .or_else(|| nested(b, a, x))
        .or_else(|| common::parse(a, b, x).map(Shape::Common))
        .or_else(|| logs::parse(a, b, x))
        .or_else(|| logs::parse(b, a, x))
}
