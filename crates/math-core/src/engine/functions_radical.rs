//! Stationary points of x/(x²+a)^(3/2), a positive.
use crate::ast::{Expr, Extremum, ExtremumKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

type Features = (Vec<Expr>, Vec<Expr>, Vec<Extremum>);

pub(super) fn scale(f: &Expr, var: &SymbolId) -> Option<Rat> {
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
    let a = q.coeff(0);
    if q.degree() != Some(2)
        || q.coeff(2) != Rat::one()
        || !q.coeff(1).is_zero()
        || !a.is_positive()
    {
        return None;
    }
    Some(a)
}

pub(super) fn features(f: &Expr, var: &SymbolId) -> Option<Features> {
    let a = scale(f, var)?;
    let half = a.checked_div(&Rat::from_i64(2)).ok()?;
    let three = Rat::from_i64(3);
    let root = QuadSurd::from_sqrt_rat(&half).ok()?;
    let outer = QuadSurd::from_sqrt_rat(&half.checked_mul(&three).ok()?).ok()?;
    let scale = Rat::from_i64(2)
        .checked_div(&Rat::from_i64(9).checked_mul(&a).ok()?)
        .ok()?;
    let height = QuadSurd::from_sqrt_rat(&three)
        .ok()?
        .checked_mul(&QuadSurd::from_rat(&scale))
        .ok()?;
    let neg = |v: &QuadSurd| {
        QuadSurd::from_rat(&Rat::zero())
            .checked_sub(v)
            .ok()
            .map(|u| u.to_expr())
    };
    let critical = vec![neg(&root)?, root.to_expr()];
    let inflections = vec![neg(&outer)?, Expr::int(0), outer.to_expr()];
    let extrema = vec![
        Extremum {
            kind: ExtremumKind::LocalMin,
            x: neg(&root)?,
            y: neg(&height)?,
        },
        Extremum {
            kind: ExtremumKind::LocalMax,
            x: root.to_expr(),
            y: height.to_expr(),
        },
    ];
    Some((critical, inflections, extrema))
}
