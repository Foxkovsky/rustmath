//! A real odd root is bijective. Replace x by t^d to compare guarded rational functions.
use super::calc_support::IntegralParts;
use super::{domain_check, domain_check_imply, eval, exact_eval};
use crate::ast::{BaseSet, Domain, Expr, FuncKind, Step, StepDetail, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeSet;

pub(super) fn equivalent(a: &Expr, b: &Expr, domain: &Domain) -> Option<bool> {
    if domain.base_set != BaseSet::Real {
        return None;
    }
    let (x, d) = find(a).or_else(|| find(b))?;
    let mut guards = BTreeSet::new();
    for e in [a, b] {
        domain_check::collect_required(e, BaseSet::Real, &mut guards);
    }
    domain_check_imply::covers_set(domain, &guards).ok()?;
    let lhs = lift(a, x, d, 0)?;
    let rhs = lift(b, x, d, 0)?;
    Some(eval::eval_diff_is_zero(&lhs, &rhs))
}

fn find(e: &Expr) -> Option<(&SymbolId, i64)> {
    match e {
        Expr::Func(FuncKind::Root, args) => {
            let [Expr::Int(n), Expr::Symbol(x)] = args.as_slice() else {
                return None;
            };
            Some((x, n.to_i64().filter(|d| (3..=9).contains(d) && d % 2 == 1)?))
        }
        Expr::Mul(items) | Expr::Add(items) => items.iter().find_map(find),
        Expr::Pow(base, _) => find(base),
        _ => None,
    }
}

fn lift(e: &Expr, x: &SymbolId, d: i64, depth: usize) -> Option<Expr> {
    if depth > 32 {
        return None;
    }
    let t = Expr::Symbol(x.clone());
    let child = |e: &Expr| lift(e, x, d, depth + 1);
    match e {
        Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
        Expr::Symbol(v) if v == x => Some(Expr::pow(t, Expr::int(d))),
        Expr::Mul(items) | Expr::Add(items) => {
            let parts = items.iter().map(child).collect::<Option<_>>()?;
            Some(if matches!(e, Expr::Mul(_)) {
                Expr::mul(parts)
            } else {
                Expr::add(parts)
            })
        }
        Expr::Func(FuncKind::Root, args) if args == &[Expr::int(d), t.clone()] => Some(t),
        Expr::Pow(base, exp) => {
            let r = exact_eval::as_rat(exp)?;
            let n = r
                .numer()
                .to_i64()
                .filter(|n| n.unsigned_abs() <= 12 && *n != 0)?;
            if **base == t && r.denom().to_i64() == Some(d) {
                return Some(Expr::pow(t, Expr::int(n)));
            }
            if !r.is_integer() {
                return None;
            }
            Some(Expr::pow(child(base)?, Expr::int(n)))
        }
        _ => None,
    }
}

// For t^d = ax + b and d odd, dx/t = (d/a) t^(d-2) dt on either side of t=0.
fn reciprocal(parts: &IntegralParts) -> Option<(UniPoly, i64, Rat)> {
    let inverse = match &parts.body {
        Expr::Mul(items) => match items.as_slice() {
            [one, inverse] if *one == Expr::int(1) => inverse,
            _ => return None,
        },
        e => e,
    };
    let Expr::Pow(base, exp) = inverse else {
        return None;
    };
    let Expr::Func(FuncKind::Root, args) = base.as_ref() else {
        return None;
    };
    let [Expr::Int(index), u] = args.as_slice() else {
        return None;
    };
    let d = index.to_i64()?;
    if **exp != Expr::int(-1) || !(3..=9).contains(&d) || d % 2 == 0 {
        return None;
    }
    let poly = UniPoly::from_expr(u, &parts.var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    let a = poly.coeff(1);
    let point = poly.coeff(0).neg_val().checked_div(&a).ok()?;
    let lo = exact_eval::constant_rational(&parts.lower)?;
    let hi = exact_eval::constant_rational(&parts.upper)?;
    if !((lo < point && point < hi) || (hi < point && point < lo)) {
        return None;
    }
    Some((poly, d, point))
}

pub(super) fn split_identity(ctx: &super::calc_support::Ctx<'_>, step: &Step) -> Option<bool> {
    let parts = super::calc_support::integral_parts(ctx, step)?;
    let (_, _, point) = reciprocal(&parts)?;
    let c = super::limit_infinity_radical::rat_expr(&point);
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return Some(false);
    };
    let [line] = lines.as_slice() else {
        return Some(false);
    };
    let integral = |a, b| Expr::integral(parts.body.clone(), Some(parts.var.clone()), Some((a, b)));
    let sum = Expr::add(vec![
        integral(parts.lower.clone(), c.clone()),
        integral(c.clone(), parts.upper.clone()),
    ]);
    Some(
        ctx.active_domain.base_set == BaseSet::Real
            && step.args == [c]
            && line.lhs.as_ref() == Some(&step.before)
            && line.chain == [sum],
    )
}

pub(super) fn reciprocal_split(parts: &IntegralParts, step: &Step) -> Option<bool> {
    let (poly, d, point) = reciprocal(parts)?;
    let [primitive, split] = step.args.as_slice() else {
        return Some(false);
    };
    if exact_eval::as_rat(split) != Some(point)
        || !super::rat_interval::is_finite_real_const(&step.after, 0)
    {
        return Some(false);
    }
    let coefficient = Rat::from_i64(d)
        .checked_div(&Rat::from_i64(d - 1))
        .ok()?
        .checked_div(&poly.coeff(1))
        .ok()?;
    let scale = |term| {
        Expr::mul(vec![
            super::limit_infinity_radical::rat_expr(&coefficient),
            term,
        ])
    };
    let u = poly.to_expr(&parts.var);
    let root = Expr::root(Expr::int(d), u.clone());
    let radical = *primitive == scale(Expr::pow(root, Expr::int(d - 1)));
    if !radical && *primitive != scale(Expr::pow(u, Expr::rat(d - 1, d))) {
        return Some(false);
    }
    let at = |v: &Expr| {
        let r = poly.eval_rat(&exact_eval::constant_rational(v)?).ok()?;
        let magnitude = super::limit_infinity_radical::rat_expr(&r.abs());
        Some(if radical {
            scale(Expr::pow(
                Expr::root(Expr::int(d), magnitude),
                Expr::int(d - 1),
            ))
        } else {
            scale(Expr::pow(magnitude, Expr::rat(d - 1, d)))
        })
    };
    let total = Expr::add(vec![
        at(&parts.upper)?,
        Expr::mul(vec![Expr::int(-1), at(&parts.lower)?]),
    ]);
    Some(
        super::trig_equiv::equivalent(&total, &step.after)
            || super::calc_deriv_equiv::equivalent_in_domain(&total, &step.after, &Domain::real()),
    )
}

// A nonzero polynomial is eventually nonzero on either tail, but may vanish at a finite point.
fn valid_powers(e: &Expr, var: &SymbolId, at_infinity: bool) -> bool {
    let child = |item: &Expr| valid_powers(item, var, at_infinity);
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Pow(base, exponent) => {
            let Some(n) = exact_eval::as_rat(exponent).filter(Rat::is_integer) else {
                return false;
            };
            child(base)
                && (n.is_positive()
                    || (at_infinity
                        && n.is_zero()
                        && matches!(UniPoly::from_expr(base, var), Ok(Some(p)) if !p.is_zero())))
        }
        Expr::Mul(items) | Expr::Add(items) => !items.is_empty() && items.iter().all(child),
        _ => false,
    }
}

// Polynomial extraction alone reduces even an identically undefined 0^0 to one.
pub(super) fn defined_polynomial(e: &Expr, var: &SymbolId, at_infinity: bool) -> Option<UniPoly> {
    if !valid_powers(e, var, at_infinity) {
        return None;
    }
    UniPoly::from_expr(e, var).ok()?
}

/// Over the reals the odd root of a monic square is the 2/d power
/// of its linear factor, including on the negative half-line.
pub(super) fn monic_square(rad: &Expr, d: i64) -> Option<Expr> {
    let symbols = rad.free_symbols();
    if symbols.len() != 1 || !(3..=11).contains(&d) || d % 2 == 0 {
        return None;
    }
    let v = symbols.first()?;
    let p = defined_polynomial(rad, v, false)?;
    if p.degree() != Some(2) || !p.coeff(2).is_one() {
        return None;
    }
    let shift = p.coeff(1).checked_div(&Rat::from_i64(2)).ok()?;
    if shift.is_zero() || shift.checked_mul(&shift).ok()? != p.coeff(0) {
        return None;
    }
    let c = if shift.is_integer() {
        Expr::Int(shift.numer())
    } else {
        Expr::Rat(shift)
    };
    Some(Expr::pow(
        Expr::add(vec![Expr::Symbol(v.clone()), c]),
        Expr::rat(2, d),
    ))
}
