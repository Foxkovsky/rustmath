//! Coordinates for comparisons with guarded zeroth powers. All cuts use
//! the original real variable, even when comparing exponential expressions.
use super::{
    Comparison, Coordinates as C, Expr, FuncKind, P, Rat, RelOp, SymbolId, literal, poly, radical,
    sqrt,
};
use crate::poly::rational::{extract_rational, is_pure_algebraic_expr};
use crate::poly::unipoly::coordinate::zero;

pub(super) fn comparison(e: &Expr, var: &SymbolId) -> Option<(RelOp, Comparison)> {
    let Expr::Rel(op, l, r) = e else { return None };
    if matches!(op, RelOp::Eq | RelOp::Neq)
        || (is_pure_algebraic_expr(l) && is_pure_algebraic_expr(r))
    {
        return None; // Rational comparisons have their own multiplicity and sample-value proof.
    }
    let (reduced, bases) = zero::reduce(e)?;
    let Expr::Rel(op, l, r) = reduced else {
        return None;
    };
    let mut required = vec![];
    for b in bases {
        let c = nonzero(&b, var, &mut required)?;
        required.push(c);
    }
    let value = if let Some(c) = radical(&l, &r, var, true) {
        c
    } else {
        let residual = difference(&l, &r);
        scalar(&residual, var, &mut required)?
    };
    Some((op, Comparison { value, required }))
}

fn difference(l: &Expr, r: &Expr) -> Expr {
    if r == &Expr::int(0) {
        return l.clone();
    }
    Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])])
}

fn nonzero(e: &Expr, x: &SymbolId, required: &mut Vec<C>) -> Option<C> {
    if let Expr::Func(FuncKind::Abs, args) = e
        && let [inner] = args.as_slice()
    {
        return nonzero(inner, x, required);
    }
    let radicand = |term: &Expr| {
        if let Expr::Func(FuncKind::Abs, args) = term
            && let [inner] = args.as_slice()
        {
            let p = poly(inner, x)?;
            return p.checked_mul(&p).ok();
        }
        poly(sqrt(term)?, x)
    };
    if let Some(a) = radicand(e) {
        return Some(C::Sum(a, P::zero(), P::one()));
    }
    if let Expr::Add(items) = e
        && let [a, b] = items.as_slice()
    {
        for (root, other) in [(a, b), (b, a)] {
            if let Some(p) = radicand(root) {
                return Some(C::Sum(p, poly(other, x)?, P::one()));
            }
            if let Some(p) = negated(root).and_then(|r| radicand(&r)) {
                return Some(C::Sum(p, poly(other, x)?.checked_neg().ok()?, P::one()));
            }
        }
    }
    scalar(e, x, required)
}

fn negated(e: &Expr) -> Option<Expr> {
    if let Some(r) = literal(e).filter(Rat::is_negative) {
        return Some(Expr::Rat(r.neg_val()));
    }
    let Expr::Mul(items) = e else { return None };
    let (sign, rest) = items.split_first()?;
    if *sign != Expr::int(-1) {
        return None;
    }
    match rest {
        [] => None,
        [v] => Some(v.clone()),
        _ => Some(Expr::mul(rest.to_vec())),
    }
}

// Compare powers via a common increasing base. In particular a base below
// one contributes a negative multiplier, even on a constant side.
fn power(e: &Expr) -> Option<(Rat, Expr)> {
    if let Some(v) = literal(e).filter(Rat::is_positive) {
        return Some((v, Expr::int(1)));
    }
    let Expr::Pow(base, exp) = e else { return None };
    Some((literal(base).filter(Rat::is_positive)?, (**exp).clone()))
}

fn exponents(e: &Expr) -> Option<Expr> {
    let Expr::Add(terms) = e else { return None };
    let [a, b] = terms.as_slice() else {
        return None;
    };
    let (left, right) = if let Some(r) = negated(b) {
        (a, r)
    } else {
        (b, negated(a)?)
    };
    let [(_, p, u), (_, q, v)] = commensurable(left, &right)?;
    Some(Expr::add(vec![
        Expr::mul(vec![Expr::int(p), u]),
        Expr::mul(vec![Expr::int(-q), v]),
    ]))
}
/// Bases, signed scales and exponents, expressed relative to a base above one.
pub(crate) fn commensurable(left: &Expr, right: &Expr) -> Option<[(Rat, i64, Expr); 2]> {
    let (l, u) = power(left)?;
    let (r, v) = power(right)?;
    let direction = |base: &Rat| {
        if base.is_one() {
            0
        } else if base > &Rat::one() {
            1
        } else {
            -1
        }
    };
    let (p, q) = if l.is_one() || r.is_one() {
        (direction(&l), direction(&r))
    } else {
        l.common_exponents(&r)?
    };
    Some([(l, p, u), (r, q, v)])
}

fn scalar(e: &Expr, x: &SymbolId, required: &mut Vec<C>) -> Option<C> {
    let residual = exponents(e);
    let form = extract_rational(residual.as_ref().unwrap_or(e), x).ok()??;
    for guard in form.guards {
        let p = poly(&guard, x)?;
        if p.degree() != Some(0) {
            required.push(C::Ratio(p, P::one()));
        }
    }
    Some(C::Ratio(form.numer, form.denom))
}
