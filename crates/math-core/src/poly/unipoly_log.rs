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
fn exponent(base: &Rat, v: &Rat) -> Option<i32> {
    (-16..=16).find(|&n| base.checked_pow(n).ok().as_ref() == Some(v))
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
        let scale = Rat::from_i64(n.into()).checked_recip().ok()?;
        return P::from_coeffs(vec![
            Rat::from_i64(m.into()).checked_mul(&scale).ok()?,
            scale,
        ])
        .ok();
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
        _ => None,
    }
}

fn exponential(l: &Expr, r: &Expr, x: &SymbolId, base: &Rat) -> Option<P> {
    let var = Expr::Symbol(x.clone());
    let is_square = |term: &Expr| -> Option<bool> {
        let Expr::Pow(a, e) = term else { return None };
        if **a == var {
            return Some(log(e)? == (&var, base.clone()));
        }
        let Expr::Pow(t, k) = e.as_ref() else {
            return None;
        };
        Some(rational(a)? == *base && **k == Expr::int(2) && log(t)? == (&var, base.clone()))
    };
    if let Expr::Add(items) = l
        && items.len() >= 2
        && items.iter().all(|v| is_square(v) == Some(true))
    {
        let target = rational(r)?
            .checked_div(&Rat::from_i64(items.len() as i64))
            .ok()?;
        let n = exponent(base, &target)?;
        return P::from_coeffs(vec![Rat::from_i64(-i64::from(n)), Rat::zero(), Rat::one()]).ok();
    }
    if !is_square(l)? {
        return None;
    }
    let Expr::Mul(v) = r else { return None };
    let [scalar, rad] = v.as_slice() else {
        return None;
    };
    let (n, arg) = root(rad)?;
    let Expr::Pow(a, p) = arg else { return None };
    if **a != var {
        return None;
    }
    let k = integer(&rational(p)?)?;
    let m = exponent(base, &rational(scalar)?)?;
    let slope = Rat::from_i64(k.into())
        .checked_div(&Rat::from_i64(n.into()))
        .ok()?;
    P::from_coeffs(vec![
        Rat::from_i64(-i64::from(m)),
        slope.neg_val(),
        Rat::one(),
    ])
    .ok()
}

pub(super) fn parse(l: &Expr, r: &Expr, x: &SymbolId) -> Option<Shape> {
    if let Some(shape) = variable(l, r, x).or_else(|| nested(l, r, x)) {
        return Some(shape);
    }
    let base = first_base(l).or_else(|| {
        if let Expr::Pow(_, k) = l {
            first_base(k)
        } else {
            None
        }
    })?;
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
