//! Check the derivative numerators without introducing nested radicals.
use crate::ast::{
    AsymptoteKind, BaseSet, Domain, Expr, ExtremumKind, FunctionAnalysis, Parity, RelOp, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn quadratic(f: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let Expr::Mul(items) = f else { return None };
    let [Expr::Symbol(x), Expr::Pow(power, inverse)] = items.as_slice() else {
        return None;
    };
    let Expr::Pow(base, exp) = power.as_ref() else {
        return None;
    };
    if x != var || **inverse != Expr::int(-1) || **exp != Expr::rat(3, 2) {
        return None;
    }
    let q = UniPoly::from_expr(base, var).ok()??;
    (q.degree() == Some(2)
        && q.coeff(0).is_positive()
        && q.coeff(1).is_zero()
        && q.coeff(2) == Rat::one())
    .then_some(q)
}

fn differentiate(p: &UniPoly, q: &UniPoly, k: i64) -> Option<UniPoly> {
    // Twice the numerator after differentiating P / Q^(k/2).
    let left = p
        .derivative()
        .ok()?
        .checked_mul(q)
        .ok()?
        .checked_scale(&Rat::from_i64(2))
        .ok()?;
    let right = q
        .derivative()
        .ok()?
        .checked_mul(p)
        .ok()?
        .checked_scale(&Rat::from_i64(k))
        .ok()?;
    left.checked_sub(&right).ok()
}

fn roots(p: &UniPoly, points: &[Expr]) -> Option<Vec<QuadSurd>> {
    if p.degree()? != points.len() {
        return None;
    }
    let mut found = Vec::new();
    for point in points {
        let x = QuadSurd::try_from_expr(point).ok()??;
        if found.contains(&x) || !p.eval_surd(&x).ok()?.is_zero() {
            return None;
        }
        found.push(x);
    }
    Some(found)
}

pub(super) fn valid(q: &UniPoly, f: &Expr, a: &FunctionAnalysis, domain: &Domain) -> Option<bool> {
    let mut intrinsic = Domain::real();
    super::domain_check::collect_required(f, BaseSet::Real, &mut intrinsic.constraints);
    // Q = x² + c > 0, so |x|/Q^(3/2) <= 1/x² away from zero.
    let [line] = a.asymptotes.as_slice() else {
        return None;
    };
    if domain != &intrinsic
        || a.domain != intrinsic
        || a.parity != Parity::Odd
        || a.x_intercepts != [Expr::int(0)]
        || line.kind != AsymptoteKind::Horizontal
        || line.expr != Expr::rel(RelOp::Eq, Expr::sym("y"), Expr::int(0))
    {
        return Some(false);
    }

    let x = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    let first = differentiate(&x, q, 3)?;
    let second = differentiate(&first, q, 5)?;
    let mut stationary = roots(&first, &a.critical_points)?;
    roots(&second, &a.inflection_points)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    for e in &a.extrema {
        let x = QuadSurd::try_from_expr(&e.x).ok()??;
        let y = QuadSurd::try_from_expr(&e.y).ok()??;
        let index = stationary.iter().position(|v| v == &x)?;
        stationary.remove(index);
        let convex = second.eval_surd(&x).ok()?.cmp_real(&zero).ok()?.is_gt();
        let square = y
            .checked_pow(2)
            .ok()?
            .checked_mul(&q.eval_surd(&x).ok()?.checked_pow(3).ok()?)
            .ok()?;
        if convex != (e.kind == ExtremumKind::LocalMin)
            || square != x.checked_pow(2).ok()?
            || x.cmp_real(&zero).ok()? != y.cmp_real(&zero).ok()?
        {
            return Some(false);
        }
    }
    Some(stationary.is_empty())
}
