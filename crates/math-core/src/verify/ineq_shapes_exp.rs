//! Independent TCB verification for rational-arg log, log-sum, common-base exponential
//! product, and exponential-factored polynomial inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_common_verify::{common_base_exp, flatten_signed};
use super::solution::difference_expr;
use super::{eval, exact_eval, interval_scan, rational_eval, sturm};

/// Adds shape-specific critical points for extended exponential/logarithmic shapes.
pub(crate) fn add_boundaries(left: &Expr, right: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    if let Some((args, diff)) = parse_log_sum_shape(left, right) {
        for a in &args {
            add_rat_roots(a, var, out);
        }
        add_rat_roots(&diff, var, out);
        return;
    }
    if let Some((_, diff, denoms)) = common_base_exp(left, right, var) {
        add_poly_roots(&diff.0, out);
        add_poly_roots(&diff.1, out);
        for d in denoms {
            add_poly_roots(&d, out);
        }
        return;
    }
    if let Some(poly) = exp_factored_poly(left, right, var) {
        add_poly_roots(&poly, out);
        return;
    }
    if !add_rat_log_boundaries(left, right, var, out) {
        let _ = add_rat_log_boundaries(right, left, var, out);
    }
}

/// Checks Sturm root completeness for extended exponential/logarithmic shapes.
pub(crate) fn is_complete(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    if let Some((args, diff)) = parse_log_sum_shape(left, right) {
        return args.iter().all(|a| covered_rat(a, var, critical))
            && covered_rat_or_zero(&diff, var, critical);
    }
    if let Some((_, (num, den), denoms)) = common_base_exp(left, right, var) {
        return (num.is_zero() || poly_covered(&num, critical))
            && poly_covered(&den, critical)
            && denoms.iter().all(|d| poly_covered(d, critical));
    }
    if let Some(poly) = exp_factored_poly(left, right, var) {
        return poly_covered(&poly, critical);
    }
    rat_log_complete(left, right, var, critical) || rat_log_complete(right, left, var, critical)
}

/// Evaluates exact sign of `left - right` at `point` for extended exp/log shapes.
pub(crate) fn sign_at(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<Ordering> {
    if let Some(ord) = log_sum_sign(left, right, var, point) {
        return Some(ord);
    }
    if let Some((base_ord, (num, den), denoms)) = common_base_exp(left, right, var) {
        for d in &denoms {
            if d.eval_surd(point).ok()?.is_zero() {
                return None;
            }
        }
        let dv = den.eval_surd(point).ok()?;
        if dv.is_zero() {
            return None;
        }
        let nv = num.eval_surd(point).ok()?;
        let rel = nv.checked_div(&dv).ok()?.sign_real().ok()?;
        return Some(if base_ord == Ordering::Greater {
            rel
        } else {
            rel.reverse()
        });
    }
    if let Some(poly) = exp_factored_poly(left, right, var) {
        return poly.eval_surd(point).ok()?.sign_real().ok();
    }
    None
}

fn add_rat_log_boundaries(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    out: &mut Vec<QuadSurd>,
) -> bool {
    if let (Some((al, bl)), Some((ar, br))) = (log_form(left), log_form(right))
        && eval::equivalent(&bl, &br)
        && exact_eval::valid_exp_base(&bl)
    {
        add_rat_roots(al, var, out);
        add_rat_roots(ar, var, out);
        add_rat_roots(&difference_expr(al, ar), var, out);
        return true;
    }
    if let Some((arg, base)) = log_form(left)
        && let Some(val) = exact_eval::constant_expr_value(&Expr::pow(base, right.clone()))
    {
        add_rat_roots(arg, var, out);
        add_rat_roots(&difference_expr(arg, &val.to_expr()), var, out);
        return true;
    }
    false
}

fn rat_log_complete(left: &Expr, right: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    if let (Some((al, bl)), Some((ar, br))) = (log_form(left), log_form(right))
        && eval::equivalent(&bl, &br)
        && exact_eval::valid_exp_base(&bl)
    {
        return covered_rat(al, var, critical)
            && covered_rat(ar, var, critical)
            && covered_rat_or_zero(&difference_expr(al, ar), var, critical);
    }
    if let Some((arg, base)) = log_form(left)
        && exact_eval::valid_exp_base(&base)
        && let Some(val) = exact_eval::constant_expr_value(&Expr::pow(base, right.clone()))
    {
        return covered_rat(arg, var, critical)
            && covered_rat_or_zero(&difference_expr(arg, &val.to_expr()), var, critical);
    }
    false
}

fn log_sum_sign(left: &Expr, right: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<Ordering> {
    let (base, pos, neg, bound) = parse_log_sum_parts(left, right)?;
    if pos.len() + neg.len() < 2 {
        return None;
    }
    let base_ord = log_base_order(&base)?;
    let mut num = QuadSurd::from_rat(&Rat::one());
    for a in &pos {
        let v = exact_eval::eval_at_point(a, var, point)?;
        if v.sign_real().ok()? != Ordering::Greater {
            return None;
        }
        num = num.checked_mul(&v).ok()?;
    }
    let mut den = bound;
    for a in &neg {
        let v = exact_eval::eval_at_point(a, var, point)?;
        if v.sign_real().ok()? != Ordering::Greater {
            return None;
        }
        den = den.checked_mul(&v).ok()?;
    }
    let rel = num.checked_sub(&den).ok()?.sign_real().ok()?;
    Some(if base_ord == Ordering::Greater {
        rel
    } else {
        rel.reverse()
    })
}

fn parse_log_sum_shape(left: &Expr, right: &Expr) -> Option<(Vec<Expr>, Expr)> {
    let (_, pos, neg, bound) = parse_log_sum_parts(left, right)?;
    if pos.len() + neg.len() < 2 {
        return None;
    }
    let mut all = pos.clone();
    all.extend(neg.clone());
    let lhs = prod_expr(&pos);
    let rhs = Expr::mul(vec![bound.to_expr(), prod_expr(&neg)]);
    Some((all, difference_expr(&lhs, &rhs)))
}

fn parse_log_sum_parts(
    left: &Expr,
    right: &Expr,
) -> Option<(Expr, Vec<Expr>, Vec<Expr>, QuadSurd)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let (mut base, mut pos, mut neg, mut const_rhs) = (None, Vec::new(), Vec::new(), Rat::zero());
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let r = exact_eval::constant_rational(term)?;
            let s = if sign > 0 { r.neg_val() } else { r };
            const_rhs = const_rhs.checked_add(&s).ok()?;
            continue;
        }
        let (c, arg, b) = unit_log(term)?;
        if !exact_eval::valid_exp_base(&b) {
            return None;
        }
        if let Some(ref existing) = base {
            if !eval::equivalent(existing, &b) {
                return None;
            }
        } else {
            base = Some(b);
        }
        if sign * c > 0 {
            pos.push(arg);
        } else {
            neg.push(arg);
        }
    }
    let base = base?;
    let bound = if const_rhs.is_zero() {
        QuadSurd::from_rat(&Rat::one())
    } else {
        let exp_e = if const_rhs.is_integer() {
            Expr::Int(const_rhs.numer())
        } else {
            Expr::Rat(const_rhs)
        };
        let v = exact_eval::constant_expr_value(&Expr::pow(base.clone(), exp_e))?;
        v.b().is_zero().then_some(v)?
    };
    Some((base, pos, neg, bound))
}

fn exp_factored_poly(left: &Expr, right: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut common: Option<(Rat, Rat)> = None;
    let mut poly_terms = Vec::new();
    for (sign, term) in terms {
        if matches!(term, Expr::Int(v) if v.is_zero()) {
            continue;
        }
        let (base_r, slope, part) = split_poly_exp(term, var)?;
        if let Some((ref cb, ref cs)) = common {
            if *cb != base_r || *cs != slope {
                return None;
            }
        } else {
            common = Some((base_r, slope));
        }
        poly_terms.push(if sign < 0 {
            Expr::mul(vec![Expr::int(-1), part])
        } else {
            part
        });
    }
    common?;
    let poly = UniPoly::from_expr(&Expr::add(poly_terms), var).ok()??;
    poly.degree().is_some_and(|d| d >= 1).then_some(poly)
}

fn split_poly_exp(term: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Expr)> {
    let items = match term {
        Expr::Mul(v) => v.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut pow, mut rest) = (None, Vec::new());
    for f in items {
        if let Expr::Pow(b, e) = f
            && exact_eval::valid_exp_base(b)
            && e.free_symbols().contains(var)
            && pow.is_none()
        {
            pow = Some((b.as_ref(), e.as_ref()));
        } else {
            rest.push(f.clone());
        }
    }
    let (base, exp) = pow?;
    let base_r = exact_eval::constant_rational(base)?;
    let ep = UniPoly::from_expr(exp, var).ok()??;
    if ep.degree() != Some(1) {
        return None;
    }
    let (slope, shift) = (ep.coeff(1), ep.coeff(0));
    if !shift.is_zero() {
        let si = shift
            .is_integer()
            .then(|| shift.numer().to_i64())
            .flatten()?;
        let si32 = i32::try_from(si).ok().filter(|n| n.unsigned_abs() <= 16)?;
        let scale = base_r.checked_pow(si32).ok()?;
        rest.push(if scale.is_integer() {
            Expr::Int(scale.numer())
        } else {
            Expr::Rat(scale)
        });
    }
    let part = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    UniPoly::from_expr(&part, var).ok()??;
    Some((base_r, slope, part))
}

fn add_rat_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    if let Some((n, d)) = rational_eval::univariate_fraction(expr, &Expr::int(0), var) {
        add_poly_roots(&n, out);
        add_poly_roots(&d, out);
    }
}

fn add_poly_roots(poly: &UniPoly, out: &mut Vec<QuadSurd>) {
    if let Some(roots) = interval_scan::roots_of(poly) {
        out.extend(roots);
    }
}

fn covered_rat(expr: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    rational_eval::univariate_fraction(expr, &Expr::int(0), var)
        .is_some_and(|(n, d)| poly_covered(&n, critical) && poly_covered(&d, critical))
}

fn covered_rat_or_zero(expr: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    rational_eval::univariate_fraction(expr, &Expr::int(0), var).is_some_and(|(n, d)| {
        (n.is_zero() || poly_covered(&n, critical)) && poly_covered(&d, critical)
    })
}

fn poly_covered(poly: &UniPoly, critical: &[QuadSurd]) -> bool {
    let Ok(count) = sturm::real_root_count(poly) else {
        return false;
    };
    let matched = critical
        .iter()
        .filter(|pt| poly.eval_surd(pt).is_ok_and(|v| v.is_zero()))
        .count();
    count == matched
}

fn log_form(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => Some((&a[0], Expr::Const(MathConst::E))),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((&a[0], Expr::int(10))),
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((&a[0], a[1].clone())),
        _ => None,
    }
}

fn unit_log(expr: &Expr) -> Option<(i8, Expr, Expr)> {
    if let Some((a, b)) = log_form(expr) {
        return Some((1, a.clone(), b));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    if matches!(first, Expr::Int(v) if v.to_i64() == Some(-1))
        && let Some((a, b)) = log_form(second)
    {
        return Some((-1, a.clone(), b));
    }
    None
}

fn log_base_order(base: &Expr) -> Option<Ordering> {
    if matches!(base, Expr::Const(MathConst::E | MathConst::Pi)) {
        return Some(Ordering::Greater);
    }
    let one = QuadSurd::from_rat(&Rat::one());
    exact_eval::constant_expr_value(base)?
        .checked_sub(&one)
        .ok()?
        .sign_real()
        .ok()
}

fn prod_expr(exprs: &[Expr]) -> Expr {
    match exprs.len() {
        0 => Expr::int(1),
        1 => exprs[0].clone(),
        _ => Expr::mul(exprs.to_vec()),
    }
}
