//! Independent critical-point completeness and exact sign evaluation for
//! affine radical (`a*root_n(u) + b OP c`) and rational-times-sqrt inequalities.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_shapes::add_roots;
use super::solution::difference_expr;
use super::{exact_eval, interval_scan, rational_eval, sturm};

pub(super) fn add_boundaries(left: &Expr, right: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    if let Some((_, deg, u, rhs)) = isolate_affine_radical(left, right) {
        if deg.is_multiple_of(2) {
            add_roots(&u, var, out);
            add_roots(&rhs, var, out);
        }
        add_roots(
            &difference_expr(&u, &Expr::pow(rhs, Expr::int(i64::from(deg)))),
            var,
            out,
        );
        return;
    }
    if let Some((factor, rad, _)) = rational_sqrt_zero(left, right, var) {
        add_roots(&rad, var, out);
        if let Some((num, den)) = rational_eval::univariate_fraction(&factor, &Expr::int(0), var) {
            if let Some(roots) = interval_scan::roots_of(&num) {
                out.extend(roots);
            }
            if let Some(roots) = interval_scan::roots_of(&den) {
                out.extend(roots);
            }
        }
    }
}

pub(super) fn is_complete(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    if let Some((_, deg, u, rhs)) = isolate_affine_radical(left, right) {
        let even_ok = !deg.is_multiple_of(2)
            || (covered_expr(&u, var, critical) && covered_or_zero(&rhs, var, critical));
        return even_ok
            && covered_expr(
                &difference_expr(&u, &Expr::pow(rhs, Expr::int(i64::from(deg)))),
                var,
                critical,
            );
    }
    if let Some((factor, rad, _)) = rational_sqrt_zero(left, right, var)
        && let Some((num, den)) = rational_eval::univariate_fraction(&factor, &Expr::int(0), var)
    {
        return covered_expr(&rad, var, critical)
            && poly_roots_covered(&num, critical)
            && poly_roots_covered(&den, critical);
    }
    false
}

pub(super) fn sign_at(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<Ordering> {
    if let Some((coeff, deg, u, rhs)) = isolate_affine_radical(left, right) {
        let ord = super::ineq_chart::nth_root_vs_expr_sign(deg, &u, &rhs, var, point)?;
        return Some(if coeff.is_negative() {
            ord.reverse()
        } else {
            ord
        });
    }
    let (factor, rad, in_denom, flipped) = if is_zero(right) {
        let (f, r, d) = parse_rational_sqrt(left, var)?;
        (f, r, d, false)
    } else if is_zero(left) {
        let (f, r, d) = parse_rational_sqrt(right, var)?;
        (f, r, d, true)
    } else {
        return None;
    };
    let r_sign = exact_eval::eval_at_point(&rad, var, point)?
        .sign_real()
        .ok()?;
    if r_sign == Ordering::Less || (in_denom && r_sign == Ordering::Equal) {
        return None;
    }
    let f_sign = exact_eval::eval_at_point(&factor, var, point)?
        .sign_real()
        .ok()?;
    let ord = if r_sign == Ordering::Equal {
        Ordering::Equal
    } else {
        f_sign
    };
    Some(if flipped { ord.reverse() } else { ord })
}

fn isolate_affine_radical(left: &Expr, right: &Expr) -> Option<(Rat, u32, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut found: Option<(Rat, u32, Expr)> = None;
    let mut rest = Vec::new();
    for (sign, term) in terms {
        if let Some((coeff, deg, rad)) = scaled_nth_radical(&term) {
            if found.is_some() {
                return None;
            }
            let signed = if sign < 0 { coeff.neg_val() } else { coeff };
            found = Some((signed, deg, rad));
        } else {
            rest.push(if sign < 0 {
                Expr::mul(vec![Expr::int(-1), term])
            } else {
                term
            });
        }
    }
    let (coeff, deg, rad) = found?;
    if coeff.is_zero() || rest.iter().any(has_radical) {
        return None;
    }
    let neg_rest = if rest.is_empty() {
        Expr::int(0)
    } else {
        Expr::mul(vec![Expr::int(-1), Expr::add(rest)])
    };
    let inv = Rat::one().checked_div(&coeff).ok()?;
    let rhs = Expr::mul(vec![Expr::Rat(inv), neg_rest]);
    Some((coeff, deg, rad, rhs))
}

fn rational_sqrt_zero(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(Expr, Expr, bool)> {
    if is_zero(right) {
        parse_rational_sqrt(left, var)
    } else if is_zero(left) {
        parse_rational_sqrt(right, var)
    } else {
        None
    }
}

pub(super) fn parse_rational_sqrt(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr, bool)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut sqrt_term: Option<(Expr, bool)> = None;
    let mut rest = Vec::new();
    for f in factors {
        if let Some((rad, in_den)) = sqrt_factor(f, var) {
            if sqrt_term.is_some() {
                return None;
            }
            sqrt_term = Some((rad, in_den));
        } else {
            if has_radical(f) {
                return None;
            }
            rest.push(f.clone());
        }
    }
    let (rad, in_den) = sqrt_term?;
    let factor = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    Some((factor, rad, in_den))
}

fn sqrt_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, bool)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [rad] = args.as_slice()
        && rad.free_symbols().contains(var)
    {
        return Some((rad.clone(), false));
    }
    if let Expr::Pow(base, exp) = expr
        && exact_eval::constant_rational(exp).is_some_and(|r| r == Rat::from_i64(-1))
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && let [rad] = args.as_slice()
        && rad.free_symbols().contains(var)
    {
        return Some((rad.clone(), true));
    }
    None
}

fn scaled_nth_radical(expr: &Expr) -> Option<(Rat, u32, Expr)> {
    if let Some((deg, rad)) = super::ineq_chart::nth_root_argument(expr) {
        return Some((Rat::one(), deg, rad.clone()));
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut found: Option<(u32, Expr)> = None;
    for f in factors {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some((deg, rad)) = super::ineq_chart::nth_root_argument(f)
        {
            found = Some((deg, rad.clone()));
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

fn covered_expr(expr: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|poly| !poly.is_zero() && poly_roots_covered(&poly, critical))
}

fn covered_or_zero(expr: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|poly| poly.is_zero() || poly_roots_covered(&poly, critical))
}

fn poly_roots_covered(poly: &UniPoly, critical: &[QuadSurd]) -> bool {
    let Ok(count) = sturm::real_root_count(poly) else {
        return false;
    };
    let found = critical
        .iter()
        .filter(|point| poly.eval_surd(point).ok().is_some_and(|v| v.is_zero()))
        .count();
    found >= count
}

fn flatten_signed(expr: &Expr, sign: i8, out: &mut Vec<(i8, Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other.clone())),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul(i, out)),
        other => out.push(other),
    }
}

fn has_radical(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _)) || expr.any_child(has_radical)
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_zero())
}
