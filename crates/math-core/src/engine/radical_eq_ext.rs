//! Extended radical equation shapes: generalized two-sqrt, product-sqrt,
//! quartic-quadratic (`a*sqrt(u) + b*root(4, u) + c = 0`), two cube roots,
//! fractional powers, and single-abs radical equations.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, Unsupported};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::alg_eq::difference;
use super::poly_extract::{num_error, rat_expr};
use super::radical_eq::Form;

/// Extended algebraic radical shapes reduced to a polynomial consequence.
pub(super) enum ExtForm {
    ProductSqrtEq {
        factor: Expr,
        radicand: Expr,
        rhs: Expr,
    },
    QuarticQuad {
        a: Rat,
        b: Rat,
        c: Expr,
        radicand: Expr,
    },
    TwoCbrt {
        first: Expr,
        second: Expr,
        rhs: Expr,
        minus: bool,
    },
    FracPow {
        base: Expr,
        p: i64,
        q: i64,
        rhs: Expr,
    },
    SingleAbsRadical {
        abs_inner: Expr,
        pos_eq: Expr,
        neg_eq: Expr,
        pos_poly: Expr,
        neg_poly: Expr,
    },
    Ext2(super::radical_eq_ext2::ExtForm2),
}

/// Attempts to parse extended radical equation forms from `left = right`.
pub(super) fn parse_extended(left: &Expr, right: &Expr) -> Option<Form> {
    if has_abs(left) || has_abs(right) {
        return parse_single_abs_radical(left, right);
    }
    if let Some(form) = parse_two_sqrt_any(left, right) {
        return Some(form);
    }
    if let Some(form) = parse_product_sqrt_eq(left, right) {
        return Some(Form::Extended(form));
    }
    if let Some(form) = parse_quartic_quad(left, right) {
        return Some(Form::Extended(form));
    }
    if let Some(form) = parse_two_cbrt(left, right) {
        return Some(Form::Extended(form));
    }
    if let Some(form) = parse_frac_pow(left, right) {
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
        ExtForm::QuarticQuad { a, b, c, radicand } => quartic_quad_target(a, b, c, radicand),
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
        ExtForm::FracPow { base, p, q, rhs } => frac_pow_target(base, *p, *q, rhs),
        ExtForm::SingleAbsRadical {
            pos_poly, neg_poly, ..
        } => {
            if canon_expand(pos_poly).ok() == canon_expand(neg_poly).ok() {
                Ok(Some(pos_poly.clone()))
            } else {
                Ok(Some(Expr::mul(vec![pos_poly.clone(), neg_poly.clone()])))
            }
        }
        ExtForm::Ext2(f) => super::radical_eq_ext2::target_polynomial(f),
    }
}

fn quartic_quad_target(a: &Rat, b: &Rat, c: &Expr, u: &Expr) -> Result<Option<Expr>, Unsupported> {
    let a2 = a.checked_mul(a).map_err(num_error)?;
    let b2 = b.checked_mul(b).map_err(num_error)?;
    let two_a = a.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let lhs = Expr::pow(
        Expr::add(vec![
            Expr::mul(vec![rat_expr(&a2), u.clone()]),
            Expr::pow(c.clone(), Expr::int(2)),
        ]),
        Expr::int(2),
    );
    let coef = Expr::add(vec![
        rat_expr(&b2),
        Expr::mul(vec![rat_expr(&two_a.neg_val()), c.clone()]),
    ]);
    let rhs = Expr::mul(vec![Expr::pow(coef, Expr::int(2)), u.clone()]);
    Ok(Some(difference(&lhs, &rhs)))
}

fn frac_pow_target(base: &Expr, p: i64, q: i64, rhs: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(m) = exact_const_power_root(rhs, q, p) {
        if p % 2 != 0 {
            return Ok(Some(difference(base, &rat_expr(&m))));
        }
        let m2 = m.checked_mul(&m).map_err(num_error)?;
        return Ok(Some(difference(
            &Expr::pow(base.clone(), Expr::int(2)),
            &rat_expr(&m2),
        )));
    }
    Ok(Some(difference(
        &Expr::pow(base.clone(), Expr::int(p)),
        &Expr::pow(rhs.clone(), Expr::int(q)),
    )))
}

fn exact_const_power_root(rhs: &Expr, q: i64, p: i64) -> Option<Rat> {
    let val = as_rat(&canon(rhs).ok()?)?;
    if val.is_negative() || p <= 0 || q <= 0 {
        return None;
    }
    let pow_q = val.checked_pow(i32::try_from(q).ok()?).ok()?;
    let m = u32::try_from(p).ok()?;
    let nr = exact_root_i64(pow_q.numer().to_i64()?, m)?;
    let dr = exact_root_i64(pow_q.denom().to_i64()?, m)?;
    Rat::from_i64(nr).checked_div(&Rat::from_i64(dr)).ok()
}

fn exact_root_i64(v: i64, m: u32) -> Option<i64> {
    if v < 0 {
        return None;
    }
    if v <= 1 {
        return Some(v);
    }
    let est = (v as f64).powf(1.0 / f64::from(m)).round() as i64;
    ((est.saturating_sub(2).max(1))..=(est.saturating_add(2)))
        .find(|&cand| cand.checked_pow(m) == Some(v))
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

fn parse_quartic_quad(left: &Expr, right: &Expr) -> Option<ExtForm> {
    let (mut sq_term, mut q_term, mut rest) = (None, None, Vec::new());
    for signed in collect_diff_terms(left, right) {
        if let Some((c, rad)) = scaled_sqrt_flat(&signed) {
            if sq_term.is_some() {
                return None;
            }
            sq_term = Some((c, canon(&rad).ok()?));
        } else if let Some((c, deg, rad)) = scaled_any_root(&signed) {
            if q_term.is_some() || deg % 4 != 0 {
                return None;
            }
            q_term = Some((c, deg, rad));
        } else if super::classify_helpers::contains_any_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    let ((a, u), (b, deg, q_rad)) = (sq_term?, q_term?);
    let k = deg / 4;
    if !(1..=8).contains(&k)
        || canon_expand(&Expr::pow(u.clone(), Expr::int(k))).ok()? != canon_expand(&q_rad).ok()?
    {
        return None;
    }
    Some(ExtForm::QuarticQuad {
        a,
        b,
        c: canon(&sum_expr(rest)).ok()?,
        radicand: u,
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

fn parse_frac_pow(left: &Expr, right: &Expr) -> Option<ExtForm> {
    let (mut found, mut rest) = (None, Vec::new());
    for signed in collect_diff_terms(left, right) {
        if let Some(fp) = scaled_frac_pow(&signed) {
            if found.is_some() {
                return None;
            }
            found = Some(fp);
        } else if super::classify_helpers::contains_any_radical(&signed) {
            return None;
        } else {
            rest.push(signed);
        }
    }
    let (c, base, p, q) = found?;
    let inv_c = Rat::one().checked_div(&c).ok()?;
    let rhs = canon(&Expr::mul(vec![rat_expr(&inv_c.neg_val()), sum_expr(rest)])).ok()?;
    Some(ExtForm::FracPow { base, p, q, rhs })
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

fn scaled_frac_pow(expr: &Expr) -> Option<(Rat, Expr, i64, i64)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut found) = (Rat::one(), None);
    for f in factors {
        if let Some(v) = as_rat(f) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else if found.is_none()
            && let Expr::Pow(b, e) = f
            && let Some(r) = as_rat(e).or_else(|| canon(e).ok().and_then(|c| as_rat(&c)))
            && let (Some(p), Some(q)) = (r.numer().to_i64(), r.denom().to_i64())
            && (1..=6).contains(&p)
            && (2..=6).contains(&q)
            && !b.free_symbols().is_empty()
        {
            found = Some((b.as_ref().clone(), p, q));
        } else {
            return None;
        }
    }
    let (base, p, q) = found?;
    (!coeff.is_zero()).then_some((coeff, base, p, q))
}

fn parse_single_abs_radical(left: &Expr, right: &Expr) -> Option<Form> {
    let mut inners = Vec::new();
    collect_abs(left, &mut inners);
    collect_abs(right, &mut inners);
    let first = canon(inners.first()?).ok()?;
    if inners
        .iter()
        .any(|e| canon(e).ok().as_ref() != Some(&first))
    {
        return None;
    }
    let pos_eq = Expr::rel(
        RelOp::Eq,
        replace_abs(left, false),
        replace_abs(right, false),
    );
    let neg_eq = Expr::rel(RelOp::Eq, replace_abs(left, true), replace_abs(right, true));
    let pos_poly = super::radical_eq::target_for_branch(&pos_eq).ok()??;
    let neg_poly = super::radical_eq::target_for_branch(&neg_eq).ok()??;
    Some(Form::Extended(ExtForm::SingleAbsRadical {
        abs_inner: first,
        pos_eq,
        neg_eq,
        pos_poly,
        neg_poly,
    }))
}

pub(super) fn has_abs(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Abs, _)) || expr.any_child(has_abs)
}

fn collect_abs(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            out.push(args[0].clone());
            collect_abs(&args[0], out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_abs(x, out));
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            collect_abs(a, out);
            collect_abs(b, out);
        }
        _ => {}
    }
}

fn replace_abs(expr: &Expr, negate: bool) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = replace_abs(&args[0], negate);
            if negate {
                Expr::mul(vec![Expr::int(-1), inner])
            } else {
                inner
            }
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_abs(x, negate)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_abs(x, negate)).collect()),
        Expr::Pow(a, b) => Expr::pow(replace_abs(a, negate), replace_abs(b, negate)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|x| replace_abs(x, negate)).collect()),
        other => other.clone(),
    }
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
