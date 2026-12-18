//! Shifted powers with an exponential scale and p-series coefficients.
use super::kernels::KernelOutcome;
use super::limits_helpers::rat_expr;
use super::series_analytic::{answer, trace};
use super::series_conv::{int_value, rat_value};
use crate::ast::{Bound, Expr, Interval, SeriesTestKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn solve(
    node: &Expr,
    coeff: &Expr,
    index: &SymbolId,
    x: &SymbolId,
    center: &Expr,
) -> Option<KernelOutcome> {
    let Expr::Sum { body, lower, .. } = node else {
        return None;
    };
    if int_value(lower)? < 1 {
        return None;
    }
    let Expr::Mul(items) = body.as_ref() else {
        return None;
    };
    let Expr::Pow(base, _) = items.iter().find(|f| f.free_symbols().contains(x))? else {
        return None;
    };
    let slope = UniPoly::from_expr(base, x).ok()??.coeff(1);
    let mut scale = slope;
    let mut degree = 0i64;
    let mut exponential = false;
    factors(coeff, index, 1, &mut scale, &mut degree, &mut exponential)?;
    if !exponential || scale.is_zero() || degree >= 0 {
        return None;
    }
    let radius = scale.abs().checked_recip().ok()?;
    let center = rat_value(center)?;
    let lo = rat_expr(&center.checked_sub(&radius).ok()?);
    let hi = rat_expr(&center.checked_add(&radius).ok()?);
    let bound = |t: Expr, alt: bool| {
        if alt || degree < -1 {
            Bound::closed(t)
        } else {
            Bound::open(t)
        }
    };
    let left = scale.is_positive();
    let interval = Interval::new(bound(lo.clone(), left), bound(hi.clone(), !left)).ok()?;
    let mut result = answer(SeriesTestKind::RatioTest, true, None);
    result.radius = Some(rat_expr(&radius));
    result.interval = Some(interval);
    let n = Expr::Symbol(index.clone());
    let harmonic = Expr::pow(n.clone(), Expr::int(degree));
    let alternating = Expr::mul(vec![Expr::pow(Expr::int(-1), n), harmonic.clone()]);
    let (a, b) = if left {
        (alternating, harmonic)
    } else {
        (harmonic, alternating)
    };
    trace(
        node,
        result,
        "kernel_series_find_radius",
        vec![("x_0", rat_expr(&center)), ("R", rat_expr(&radius))],
        "series_power_radius",
        vec![("x_1", lo), ("a_n", a), ("x_2", hi), ("b_n", b)],
    )
}

fn factors(
    f: &Expr,
    v: &SymbolId,
    k: i64,
    scale: &mut Rat,
    d: &mut i64,
    exponential: &mut bool,
) -> Option<()> {
    if !(1..=16).contains(&k.unsigned_abs()) {
        return None;
    }
    match f {
        Expr::Mul(items) => items
            .iter()
            .try_for_each(|a| factors(a, v, k, scale, d, exponential)),
        Expr::Pow(b, e) if **e == Expr::Symbol(v.clone()) => {
            let value = rat_value(b)?.checked_pow(i32::try_from(k).ok()?).ok()?;
            *scale = scale.checked_mul(&value).ok()?;
            *exponential = true;
            Some(())
        }
        Expr::Pow(b, e) => factors(b, v, k.checked_mul(int_value(e)?)?, scale, d, exponential),
        Expr::Symbol(s) if s == v => {
            *d = d.checked_add(k)?;
            Some(())
        }
        _ if int_value(f) == Some(1) => Some(()),
        _ => None,
    }
}
