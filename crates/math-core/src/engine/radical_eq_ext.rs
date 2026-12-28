//! Extended radical equation shapes: generalized two-sqrt, product-sqrt,
//! and cube-root equation reductions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, Unsupported};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::alg_eq::difference;
use super::poly_extract::rat_expr;
use super::radical_eq::Form;

/// Extended algebraic radical shapes reduced to a polynomial consequence.
pub(super) enum ExtForm {
    ProductSqrtEq {
        factor: Expr,
        radicand: Expr,
        rhs: Expr,
    },
    TwoCbrt {
        first: Expr,
        second: Expr,
        rhs: Expr,
        minus: bool,
    },
    Ext2(super::radical_eq_ext2::ExtForm2),
}

/// Attempts to parse extended radical equation forms from `left = right`.
pub(super) fn parse_extended(left: &Expr, right: &Expr) -> Option<Form> {
    if let Some(form) = parse_two_sqrt_any(left, right) {
        return Some(form);
    }
    if let Some(form) = parse_product_sqrt_eq(left, right) {
        return Some(Form::Extended(form));
    }
    if let Some(form) = parse_two_cbrt(left, right) {
        return Some(Form::Extended(form));
    }
    super::radical_eq_ext2::parse(left, right).map(|f| Form::Extended(ExtForm::Ext2(f)))
}

/// Returns the polynomial consequence `P(x)` for an extended radical form.
pub(super) fn target_polynomial(form: &ExtForm) -> Result<Option<Expr>, Unsupported> {
    match form {
        ExtForm::ProductSqrtEq {
            factor,
            radicand,
            rhs,
        } => Ok(Some(difference(
            &Expr::mul(vec![
                Expr::pow(factor.clone(), Expr::int(2)),
                radicand.clone(),
            ]),
            &Expr::pow(rhs.clone(), Expr::int(2)),
        ))),
        ExtForm::TwoCbrt {
            first,
            second,
            rhs,
            minus,
        } => {
            let s = if *minus { -1 } else { 1 };
            let c3 = Expr::pow(rhs.clone(), Expr::int(3));
            let inner = Expr::add(vec![
                c3.clone(),
                Expr::mul(vec![Expr::int(-1), first.clone()]),
                Expr::mul(vec![Expr::int(-s), second.clone()]),
            ]);
            Ok(Some(difference(
                &Expr::pow(inner, Expr::int(3)),
                &Expr::mul(vec![Expr::int(27 * s), c3, first.clone(), second.clone()]),
            )))
        }
        ExtForm::Ext2(f) => super::radical_eq_ext2::target_polynomial(f),
    }
}

fn parse_two_sqrt_any(left: &Expr, right: &Expr) -> Option<Form> {
    let (mut sqrts, mut rest) = (Vec::new(), Vec::new());
    for signed in collect_diff_terms(left, right) {
        if let Some((c, rad)) = scaled_sqrt_flat(&signed) {
            sqrts.push((c, rad));
        } else if super::classify_helpers::contains_any_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    if sqrts.len() != 2 {
        return None;
    }
    let (mut c1, r1) = sqrts.remove(0);
    let (mut c2, r2) = sqrts.remove(0);
    let mut other = Expr::mul(vec![Expr::int(-1), sum_expr(rest)]);
    if c1.is_negative() {
        c1 = c1.neg_val();
        c2 = c2.neg_val();
        other = Expr::mul(vec![Expr::int(-1), other]);
    }
    Some(Form::TwoSqrt {
        first: scale_radicand(&r1, &c1)?,
        second: scale_radicand(&r2, &c2)?,
        other: canon(&other).ok()?,
        minus: c2.is_negative(),
    })
}

fn scale_radicand(rad: &Expr, coeff: &Rat) -> Option<Expr> {
    let sq = coeff.checked_mul(coeff).ok()?;
    if sq.is_one() {
        Some(rad.clone())
    } else {
        canon(&Expr::mul(vec![rat_expr(&sq), rad.clone()])).ok()
    }
}

fn parse_product_sqrt_eq(left: &Expr, right: &Expr) -> Option<ExtForm> {
    let (mut prod, mut rest) = (None, Vec::new());
    for signed in collect_diff_terms(left, right) {
        if let Some((f, r)) = super::m2_radical_filter::product_sqrt(&signed) {
            if prod.is_some() {
                return None;
            }
            prod = Some((f, r));
        } else if super::classify_helpers::contains_any_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    let (factor, radicand) = prod?;
    let rhs = canon(&Expr::mul(vec![Expr::int(-1), sum_expr(rest)])).ok()?;
    Some(ExtForm::ProductSqrtEq {
        factor,
        radicand,
        rhs,
    })
}

fn parse_two_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm> {
    let (mut cbrts, mut rest) = (Vec::new(), Vec::new());
    for signed in collect_diff_terms(left, right) {
        if let Some((c, 3, rad)) = scaled_any_root(&signed)
            && (c.is_one() || c.neg_val().is_one())
        {
            cbrts.push((c.is_negative(), rad));
        } else if super::classify_helpers::contains_any_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    if cbrts.len() != 2 {
        return None;
    }
    let ((n1, r1), (n2, r2)) = (cbrts.remove(0), cbrts.remove(0));
    let mut rhs = Expr::mul(vec![Expr::int(-1), sum_expr(rest)]);
    let minus = if n1 {
        rhs = Expr::mul(vec![Expr::int(-1), rhs]);
        !n2
    } else {
        n2
    };
    Some(ExtForm::TwoCbrt {
        first: r1,
        second: r2,
        rhs: canon(&rhs).ok()?,
        minus,
    })
}

pub(super) fn scaled_sqrt_flat(expr: &Expr) -> Option<(Rat, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut rad) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = as_rat(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if rad.is_none()
            && let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
        {
            rad = Some(args[0].clone());
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, rad?))
}

pub(super) fn scaled_any_root(expr: &Expr) -> Option<(Rat, i64, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = as_rat(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if found.is_none()
            && let Expr::Func(FuncKind::Root, args) = f
            && args.len() == 2
            && let Expr::Int(v) = &args[0]
            && let Some(d) = v.to_i64().filter(|d| (3..=32).contains(d))
        {
            found = Some((d, args[1].clone()));
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

pub(super) fn collect_diff_terms(left: &Expr, right: &Expr) -> Vec<Expr> {
    let mut raw = Vec::new();
    flatten_signed(left, 1, &mut raw);
    flatten_signed(right, -1, &mut raw);
    raw.into_iter()
        .filter(|(_, t)| !matches!(t, Expr::Int(v) if v.is_zero()))
        .map(|(s, t)| {
            if s < 0 {
                Expr::mul(vec![Expr::int(-1), t.clone()])
            } else {
                t.clone()
            }
        })
        .collect()
}

fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_signed(x, sign, out)),
        other => out.push((sign, other)),
    }
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

pub(super) fn sum_expr(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}
