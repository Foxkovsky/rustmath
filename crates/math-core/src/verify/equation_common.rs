//! Check cleared denominators, real inverse branches and the unique cubic root.
use super::{Expr, P, Q, Rat, SymbolId};
use crate::ast::{FuncKind, Root};
use crate::poly::unipoly::coordinate::common::Coordinate;

pub(super) fn reduction(c: &Coordinate, x: &SymbolId) -> Option<(P, Expr)> {
    let mut expanded = vec![Rat::zero(); c.stride * c.reduced.degree()? + 1];
    for (i, v) in c.reduced.coeffs().iter().enumerate() {
        expanded[i * c.stride] = v.clone();
    }
    let p = P::from_coeffs(expanded).ok()?;
    if c.denominator.is_zero() || p.checked_mul(&c.denominator).ok()? != c.numerator {
        return None;
    }
    Some((c.reduced.clone(), c.atom(x)))
}

pub(super) fn preimage(c: &Coordinate, t: &Q) -> Option<Vec<(Expr, bool)>> {
    if c.n.is_multiple_of(2) && t.sign_real().ok()?.is_lt() {
        return Some(vec![]);
    }
    if c.stride > 1 {
        if !c.n.is_multiple_of(2) || c.denominator != P::one() {
            return None;
        }
        let x = if *t == Q::from_rat(&Rat::one()) {
            Expr::int(1)
        } else {
            Expr::pow(t.to_expr(), Expr::rat(i64::from(c.n), c.stride as i64))
        };
        return Some(vec![(x, true)]);
    }
    let valid = !c.denominator.eval_surd(t).ok()?.is_zero();
    if !c.numerator.eval_surd(t).ok()?.is_zero() {
        return None;
    }
    Some(vec![(t.checked_pow(c.n).ok()?.to_expr(), valid)])
}

fn cube(e: &Expr) -> Option<Q> {
    let Expr::Func(FuncKind::Root, args) = e else {
        return None;
    };
    let [degree, rad] = args.as_slice() else {
        return None;
    };
    let q = Q::try_from_expr(rad).ok()??;
    (*degree == Expr::int(3) && q.to_expr() == *rad && q.sign_real().ok()?.is_gt()).then_some(q)
}

pub(super) fn cubic(c: &Coordinate, roots: &[Root]) -> Option<bool> {
    let [
        Root {
            expr: Expr::Pow(t, n),
            multiplicity: 1,
        },
    ] = roots
    else {
        return None;
    };
    let Expr::Add(parts) = t.as_ref() else {
        return None;
    };
    let [shift, u, v] = parts.as_slice() else {
        return None;
    };
    let a = Q::try_from_expr(shift).ok()??;
    if **n != Expr::int(i64::from(c.n))
        || c.stride != 1
        || c.denominator != P::one()
        || a.to_expr() != *shift
        || !a.b().is_zero()
        || !a.a().is_positive()
    {
        return None;
    }
    let (u, v) = (cube(u)?, cube(v)?);
    let p = c.reduced.monic().ok()?;
    // At t=a+U+V, the depressed cubic vanishes if UV=a² and U³+V³=-p(a).
    Some(
        super::super::sturm::real_root_count(&p).ok()? == 1
            && p.coeff(2) == a.a().checked_mul(&Rat::from_i64(-3)).ok()?
            && p.coeff(1).is_zero()
            && u.checked_mul(&v).ok()? == a.checked_pow(6).ok()?
            && u.checked_add(&v).ok()? == Q::from_rat(&p.eval_rat(a.a()).ok()?.neg_val()),
    )
}
