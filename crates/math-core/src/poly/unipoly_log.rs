//! Polynomial coordinates for nested and common-base logarithms.
use super::{Expr, FuncKind, P, Rat, Shape, SymbolId, rational, root};

fn log(e: &Expr) -> Option<(&Expr, Rat)> {
    let Expr::Func(FuncKind::Log, args) = e else {
        return None;
    };
    let [a, b] = args.as_slice() else { return None };
    let base = rational(b)?;
    (base.is_positive() && !base.is_one()).then_some((a, base))
}
fn integer(v: &Rat) -> Option<i32> {
    if !v.is_integer() {
        return None;
    }
    i32::try_from(v.numer().to_i64()?)
        .ok()
        .filter(|v| (-16..=16).contains(v))
}
fn exponent(base: &Rat, value: &Rat) -> Option<Rat> {
    if value.is_one() {
        return Some(Rat::zero());
    }
    if value == base {
        return Some(Rat::one());
    }
    crate::canon::eval::exact_log(base, value).ok()?
}

fn nested(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    let (mut inner, base) = log(l)?;
    let mut value = base.checked_pow(integer(&rational(r)?)?).ok()?;
    for _ in 0..5 {
        let (atom, k) = if let Expr::Pow(a, e) = inner
            && **e == Expr::int(2)
        {
            (a.as_ref(), 2)
        } else {
            (inner, 1)
        };
        let (arg, b) = log(atom)?;
        let (body, excluded) = super::zero::split(arg, x)?;
        if let Some(p) = P::from_expr(&body, x).ok()?
            && p.degree() == Some(1)
        {
            let mut coeffs = vec![Rat::zero(); k + 1];
            coeffs[0] = value.neg_val();
            coeffs[k] = Rat::one();
            return Some(Shape::Log {
                atom: atom.clone(),
                base: b,
                argument: p,
                excluded,
                polynomial: P::from_coeffs(coeffs).ok()?,
            });
        }
        if k != 1 {
            return None;
        }
        value = b.checked_pow(integer(&value)?).ok()?;
        inner = arg;
    }
    None
}

fn variable(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    let Expr::Func(FuncKind::Log, args) = l else {
        return None;
    };
    let [Expr::Add(items), base] = args.as_slice() else {
        return None;
    };
    if rational(r)?.checked_mul(&Rat::from_i64(2)).ok()? != Rat::one() {
        return None;
    }
    let mut p = P::zero();
    let mut k = Rat::zero();
    let mut found = false;
    for term in items {
        if let Some(q) = P::from_expr(term, x).ok()? {
            p = p.checked_add(&q).ok()?;
            continue;
        }
        let (coefficient, atom) = match term {
            Expr::Mul(v) => match v.as_slice() {
                [a, b] => (rational(a)?, b),
                _ => return None,
            },
            _ => (Rat::one(), term),
        };
        let (2, arg) = root(atom)? else { return None };
        if arg != base {
            return None;
        }
        found = true;
        k = k.checked_add(&coefficient).ok()?;
    }
    if !found {
        return None;
    }
    Some(Shape::Variable(p, k, P::from_expr(base, x).ok()??))
}

// With t=log_b(x), log_(b^n)(b^m*x)=(t+m)/n.
fn replace(e: &Expr, x: &SymbolId, base: &Rat) -> Option<P> {
    if let Some((arg, b)) = log(e) {
        let p = P::from_expr(arg, x).ok()??;
        if p.degree()? != 1 || !p.coeff(0).is_zero() {
            return None;
        }
        let m = exponent(base, &p.coeff(1))?;
        let n = exponent(base, &b)?;
        let scale = n.checked_recip().ok()?;
        return P::from_coeffs(vec![m.checked_mul(&scale).ok()?, scale]).ok();
    }
    match e {
        Expr::Add(v) => v
            .iter()
            .try_fold(P::zero(), |a, t| a.checked_add(&replace(t, x, base)?).ok()),
        Expr::Mul(v) => v
            .iter()
            .try_fold(P::one(), |a, t| a.checked_mul(&replace(t, x, base)?).ok()),
        Expr::Pow(a, b) if **b == Expr::int(2) => {
            let p = replace(a, x, base)?;
            p.checked_mul(&p).ok()
        }
        _ => Some(P::constant(rational(e)?)),
    }
}
fn first_base(e: &Expr) -> Option<Rat> {
    if let Some((_, b)) = log(e) {
        return Some(b);
    }
    match e {
        Expr::Add(v) | Expr::Mul(v) => v.iter().find_map(first_base),
        Expr::Pow(a, k) => first_base(a).or_else(|| first_base(k)),
        _ => first_base(root(e)?.1),
    }
}

// On x > 0 a product is c b^P(t), c > 0, t = log_b(x). Keep the
// coefficient outside until taking a power or comparing the two sides.
// Only replace() admits a logarithm, and it requires argument b^m x.
// Thus a log in the original input forces exactly this half-line.
fn product(e: &Expr, x: &SymbolId, b: &Rat) -> Option<(Rat, P)> {
    let level = |a| {
        let (c, p) = product(a, x, b)?;
        p.checked_add(&P::constant(exponent(b, &c)?)).ok()
    };
    if let Some(c) = rational(e) {
        return c.is_positive().then_some((c, P::zero()));
    }
    if let Some((n, a)) = root(e) {
        let scale = Rat::from_i64(n.into()).checked_recip().ok()?;
        return Some((Rat::one(), level(a)?.checked_scale(&scale).ok()?));
    }
    match e {
        Expr::Symbol(v) if v == x => Some((Rat::one(), P::from_expr(e, x).ok()??)),
        Expr::Pow(a, k) => Some((Rat::one(), level(a)?.checked_mul(&replace(k, x, b)?).ok()?)),
        Expr::Mul(items) => items
            .iter()
            .try_fold((Rat::one(), P::zero()), |(c, p), item| {
                let (d, q) = product(item, x, b)?;
                Some((c.checked_mul(&d).ok()?, p.checked_add(&q).ok()?))
            }),
        Expr::Add(items) => {
            let (first, rest) = items.split_first()?;
            let (mut c, p) = product(first, x, b)?;
            for item in rest {
                let (d, q) = product(item, x, b)?;
                let shift = q.checked_sub(&p).ok()?;
                if shift.degree().is_some_and(|n| n > 0) {
                    return None;
                }
                let factor = b.checked_pow(integer(&shift.coeff(0))?).ok()?;
                c = c.checked_add(&d.checked_mul(&factor).ok()?).ok()?;
            }
            Some((c, p))
        }
        _ => None,
    }
}

fn exponential(l: &Expr, r: &Expr, x: &SymbolId, b: &Rat) -> Option<P> {
    let (c, p) = product(l, x, b)?;
    let (d, q) = product(r, x, b)?;
    let shift = exponent(b, &d.checked_div(&c).ok()?)?;
    p.checked_sub(&q)
        .ok()?
        .checked_sub(&P::constant(shift))
        .ok()
}

pub(super) fn parse(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    if let Some(shape) = variable(l, r, x).or_else(|| nested(l, r, x)) {
        return Some(shape);
    }
    let base = first_base(l)?;
    let p = exponential(l, r, x, &base).or_else(|| {
        replace(l, x, &base)?
            .checked_sub(&replace(r, x, &base)?)
            .ok()
    })?;
    if p.degree() != Some(2) {
        return None;
    }
    let arg = Expr::Symbol(x.clone());
    let b = if base.is_integer() {
        Expr::Int(base.numer())
    } else {
        Expr::Rat(base.clone())
    };
    Some(Shape::Log {
        atom: Expr::func(FuncKind::Log, vec![arg.clone(), b]),
        excluded: Vec::new(),
        base,
        argument: P::from_expr(&arg, x).ok()??,
        polynomial: p,
    })
}
