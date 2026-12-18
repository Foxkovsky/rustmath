//! Reject unsupported bounds before expanding powers or substituting endpoints.
use super::{Axis, Expr, FuncKind, MathConst, MultiPoly, split};

fn polynomial_budget(e: &Expr) -> Option<usize> {
    let cost = match e {
        Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_) => 1,
        Expr::Pow(b, n)
            if matches!(b.as_ref(), Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_))
                && matches!(n.as_ref(),Expr::Int(i) if matches!(i.to_i64(),Some(1..=12))) =>
        {
            1
        }
        Expr::Add(xs) if !xs.is_empty() => xs
            .iter()
            .try_fold(0usize, |n, x| n.checked_add(polynomial_budget(x)?))?,
        Expr::Mul(xs) if !xs.is_empty() => xs
            .iter()
            .try_fold(1usize, |n, x| n.checked_mul(polynomial_budget(x)?))?,
        _ => return None,
    };
    (cost <= 32).then_some(cost)
}

pub(super) fn poly(e: &Expr) -> Option<MultiPoly> {
    polynomial_budget(e)?;
    MultiPoly::from_expr(e).ok()?
}

pub(super) fn admits(input: &Expr) -> Option<()> {
    let (outer, mut body) = split(input)?;
    if outer.lo != &Expr::int(0) {
        return None;
    }
    let mut names = outer.hi.free_symbols();
    if !names.insert(outer.var.clone()) {
        return None;
    }
    for _ in 0..2 {
        let (axis, b) = split(body)?;
        if !axis.lo.free_symbols().is_subset(&names)
            || !axis.hi.free_symbols().is_subset(&names)
            || !names.insert(axis.var.clone())
        {
            return None;
        }
        if let Expr::Pow(base, exponent) = b
            && base.as_ref() == &Expr::Const(MathConst::E)
        {
            let Expr::Func(FuncKind::Sqrt, args) = axis.hi else {
                return None;
            };
            if args.len() != 1 || outer.hi == &Expr::sym("r") || outer.hi == &Expr::sym("θ") {
                return None;
            }
            polynomial_budget(exponent)?;
            polynomial_budget(args.first()?)?;
            return Some(());
        }
        if let Expr::Mul(xs) = b
            && let [Expr::Symbol(_), Expr::Pow(den, n)] = xs.as_slice()
            && n.as_ref() == &Expr::int(-1)
        {
            polynomial_budget(den)?;
            return Some(());
        }
        regular_slice(&outer, &axis)?;
        body = b;
        if !matches!(body, Expr::Integral { .. }) {
            polynomial_budget(body)?;
            return body.free_symbols().is_subset(&names).then_some(());
        }
    }
    None
}

fn regular_slice(x: &Axis<'_>, axis: &Axis<'_>) -> Option<()> {
    let lo = poly(axis.lo)?;
    let hi = match axis.hi {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && lo.is_zero() => poly(args.first()?)?,
        e => poly(e)?,
    };
    let width = hi.checked_sub(&lo).ok()?;
    let complement = poly(x.hi)?
        .checked_sub(&MultiPoly::var(x.var.clone()))
        .ok()?;
    let ordered = |p: &MultiPoly| p == &complement || p.terms().values().all(|q| q.is_positive());
    (ordered(&lo)
        && ordered(&width)
        && !width.is_zero()
        && lo.terms().len() <= 4
        && hi.terms().len() <= 4)
        .then_some(())
}
