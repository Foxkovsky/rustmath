#![forbid(unsafe_code)]
//! Independent exact dominant-asymptotic verifier at `±inf` for nested radicals
//! and rational-base exponential sequences.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};

use super::limit_param_dom::{is_defined_at_point, is_real_domain};
use super::{calc_deriv_equiv, exact_eval, m4_support, trig_equiv};

const MAX_DOM_DEPTH: usize = 48;

/// Exact dominant asymptotic `coeff * exp_base^t * t^poly` as `t -> +inf`.
#[derive(Clone, Debug)]
pub(super) struct DomTerm {
    pub(super) coeff: Expr,
    pub(super) sign: i8,
    pub(super) exp_base: Rat,
    pub(super) poly: Rat,
}

/// Independently verifies nested-radical, conjugate, and exponential-ratio limits at `±inf`.
pub(crate) fn dominant_radical_or_exp_limit(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
    dom: &Domain,
) -> bool {
    if !is_real_domain(dom) || !is_defined_at_point(claimed, dom, 0) {
        return false;
    }
    let Some(positive) = signed_inf(point) else {
        return false;
    };
    if let Some(val) = eval_dom_limit(body, var, positive)
        && equiv_real(&val, claimed, dom)
    {
        return true;
    }
    if let Some(rationalized) = rationalize_conjugate_inf(body, var, positive)
        && let Some(val) = eval_dom_limit(&rationalized, var, positive)
        && equiv_real(&val, claimed, dom)
    {
        return true;
    }
    false
}

pub(super) fn signed_inf(point: &Expr) -> Option<bool> {
    if point.is_pos_infinity() {
        Some(true)
    } else if point.is_neg_infinity() {
        Some(false)
    } else {
        None
    }
}

fn eval_dom_limit(expr: &Expr, var: &SymbolId, positive: bool) -> Option<Expr> {
    let term = dom_asym(expr, var, positive, 0)?;
    match (term.exp_base, term.poly).cmp(&(Rat::one(), Rat::zero())) {
        Ordering::Less => Some(Expr::int(0)),
        Ordering::Equal => Some(term.coeff),
        Ordering::Greater => None,
    }
}

pub(super) fn dom_asym(
    expr: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<DomTerm> {
    if depth > MAX_DOM_DEPTH {
        return None;
    }
    let next = depth + 1;
    if !expr.free_symbols().contains(var) {
        let sign = const_sign(expr, 0)?;
        return Some(DomTerm {
            coeff: expr.clone(),
            sign,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(DomTerm {
            coeff: Expr::int(if positive { 1 } else { -1 }),
            sign: if positive { 1 } else { -1 },
            exp_base: Rat::one(),
            poly: Rat::one(),
        }),
        Expr::Mul(items) => items.iter().try_fold(
            DomTerm {
                coeff: Expr::int(1),
                sign: 1,
                exp_base: Rat::one(),
                poly: Rat::zero(),
            },
            |acc, item| mul_dom(&acc, &dom_asym(item, var, positive, next)?),
        ),
        Expr::Add(items) => sum_dom(items, var, positive, next),
        Expr::Pow(base, exp) => pow_dom(base, exp, var, positive, next),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            root_dom(&dom_asym(&args[0], var, positive, next)?, 2)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = exact_eval::constant_rational(&args[0])?;
            let k = deg.is_integer().then(|| deg.numer().to_i64())??;
            if !(2..=12).contains(&k) {
                return None;
            }
            root_dom(&dom_asym(&args[1], var, positive, next)?, k)
        }
        _ => None,
    }
}

fn mul_dom(a: &DomTerm, b: &DomTerm) -> Option<DomTerm> {
    if a.sign == 0 || b.sign == 0 {
        return Some(DomTerm {
            coeff: Expr::int(0),
            sign: 0,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    Some(DomTerm {
        coeff: Expr::mul(vec![a.coeff.clone(), b.coeff.clone()]),
        sign: a.sign * b.sign,
        exp_base: a.exp_base.checked_mul(&b.exp_base).ok()?,
        poly: a.poly.checked_add(&b.poly).ok()?,
    })
}

fn sum_dom(items: &[Expr], var: &SymbolId, positive: bool, depth: usize) -> Option<DomTerm> {
    let mut grouped: BTreeMap<(Rat, Rat), Vec<DomTerm>> = BTreeMap::new();
    for item in items {
        let term = dom_asym(item, var, positive, depth)?;
        if term.sign == 0 {
            continue;
        }
        grouped
            .entry((term.exp_base.clone(), term.poly.clone()))
            .or_default()
            .push(term);
    }
    let (max_key, terms) = grouped.into_iter().next_back()?;
    let coeffs: Vec<Expr> = terms.iter().map(|t| t.coeff.clone()).collect();
    let coeff = if coeffs.len() == 1 {
        coeffs[0].clone()
    } else {
        Expr::add(coeffs)
    };
    let sign = if terms.iter().all(|t| t.sign > 0) {
        1
    } else if terms.iter().all(|t| t.sign < 0) {
        -1
    } else {
        let s = const_sign(&coeff, 0)?;
        if s == 0 {
            return None;
        }
        s
    };
    Some(DomTerm {
        coeff,
        sign,
        exp_base: max_key.0,
        poly: max_key.1,
    })
}

fn pow_dom(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<DomTerm> {
    if !base.free_symbols().contains(var) {
        return exp_base_dom(base, exp, var, positive);
    }
    let power = exact_eval::constant_rational(exp)?;
    let inner = dom_asym(base, var, positive, depth)?;
    if inner.sign == 0 {
        return power.is_positive().then(|| DomTerm {
            coeff: Expr::int(0),
            sign: 0,
            exp_base: Rat::one(),
            poly: Rat::zero(),
        });
    }
    let den = power.denom().to_i64()?;
    let num = power.numer().to_i64()?;
    let rooted = if den == 1 {
        inner
    } else if (2..=12).contains(&den) {
        root_dom(&inner, den)?
    } else {
        return None;
    };
    let p = i32::try_from(num).ok()?;
    let sign = if rooted.sign < 0 && num.rem_euclid(2) != 0 {
        -1
    } else {
        1
    };
    Some(DomTerm {
        coeff: Expr::pow(rooted.coeff, Expr::int(num)),
        sign,
        exp_base: rooted.exp_base.checked_pow(p).ok()?,
        poly: rooted.poly.checked_mul(&Rat::from_i64(num)).ok()?,
    })
}

fn exp_base_dom(base: &Expr, exp: &Expr, var: &SymbolId, positive: bool) -> Option<DomTerm> {
    let b = exact_eval::constant_rational(base)?;
    if !b.is_positive() {
        return None;
    }
    let slope = linear_slope_no_shift(exp, var)?;
    if !slope.is_integer() {
        return None;
    }
    let k = i32::try_from(slope.numer().to_i64()?).ok()?;
    let signed_k = if positive { k } else { k.checked_neg()? };
    let exp_base = b.checked_pow(signed_k).ok()?;
    Some(DomTerm {
        coeff: Expr::int(1),
        sign: 1,
        exp_base,
        poly: Rat::zero(),
    })
}

fn root_dom(inner: &DomTerm, k: i64) -> Option<DomTerm> {
    if !inner.exp_base.is_one() || inner.sign == 0 || (k % 2 == 0 && inner.sign < 0) {
        return None;
    }
    let inv = Rat::new(Int::one(), Int::from_i64(k)).ok()?;
    let poly = inner.poly.checked_mul(&inv).ok()?;
    let coeff = if k == 2 {
        Expr::func(FuncKind::Sqrt, vec![inner.coeff.clone()])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(k), inner.coeff.clone()])
    };
    Some(DomTerm {
        coeff,
        sign: if inner.sign < 0 { -1 } else { 1 },
        exp_base: Rat::one(),
        poly,
    })
}

/// Rationalizes `scale * (sqrt(A) - sqrt(B))` ONLY when `A -> +inf` and `B -> +inf`.
pub(super) fn rationalize_conjugate_inf(
    body: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Option<Expr> {
    let (scale, a, b) = split_sqrt_diff(body)?;
    for factor in &scale {
        dom_asym(factor, var, positive, 0)?;
    }
    let da = dom_asym(&a, var, positive, 0)?;
    let db = dom_asym(&b, var, positive, 0)?;
    if da.sign <= 0
        || db.sign <= 0
        || (da.exp_base, da.poly) <= (Rat::one(), Rat::zero())
        || (db.exp_base, db.poly) <= (Rat::one(), Rat::zero())
    {
        return None;
    }
    let diff_ab = exact_sub_matching_addends(&a, &b);
    let mut num_factors = scale;
    num_factors.push(diff_ab);
    let numer = if num_factors.len() == 1 {
        num_factors.remove(0)
    } else {
        Expr::mul(num_factors)
    };
    let denom = Expr::add(vec![
        Expr::func(FuncKind::Sqrt, vec![a]),
        Expr::func(FuncKind::Sqrt, vec![b]),
    ]);
    Some(Expr::mul(vec![numer, Expr::pow(denom, Expr::int(-1))]))
}

fn split_sqrt_diff(expr: &Expr) -> Option<(Vec<Expr>, Expr, Expr)> {
    if let Expr::Add(items) = expr
        && let [first, second] = items.as_slice()
        && let (Some((s1, f1, r1)), Some((s2, f2, r2))) =
            (scaled_signed_sqrt(first), scaled_signed_sqrt(second))
        && s1 != s2
        && f1 == f2
    {
        return Some(if s1 > 0 { (f1, r1, r2) } else { (f1, r2, r1) });
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut scale = Vec::new();
    let mut diff = None;
    for f in factors {
        if diff.is_none()
            && let Some(pair) = parse_two_sqrt_diff(f)
        {
            diff = Some(pair);
        } else {
            scale.push(f.clone());
        }
    }
    let (a, b) = diff?;
    Some((scale, a, b))
}

fn scaled_signed_sqrt(expr: &Expr) -> Option<(i8, Vec<Expr>, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut sign, mut rad, mut rest) = (1i8, None, Vec::new());
    for f in factors {
        if exact_eval::constant_rational(f).is_some_and(|r| r == Rat::from_i64(-1)) {
            sign = -sign;
        } else if rad.is_none()
            && let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
        {
            rad = Some(args[0].clone());
        } else {
            rest.push(f.clone());
        }
    }
    Some((sign, rest, rad?))
}

fn parse_two_sqrt_diff(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    let ((s1, f1, r1), (s2, f2, r2)) = (scaled_signed_sqrt(first)?, scaled_signed_sqrt(second)?);
    if s1 == s2 || !f1.is_empty() || !f2.is_empty() {
        return None;
    }
    Some(if s1 > 0 { (r1, r2) } else { (r2, r1) })
}

fn exact_sub_matching_addends(a: &Expr, b: &Expr) -> Expr {
    let (mut left, mut right) = (Vec::new(), Vec::new());
    flatten_add(a, &mut left);
    flatten_add(b, &mut right);
    let mut rem_left = Vec::new();
    for term in left {
        if let Some(pos) = right.iter().position(|r| *r == term) {
            right.remove(pos);
        } else {
            rem_left.push(term.clone());
        }
    }
    for term in right {
        rem_left.push(Expr::mul(vec![Expr::int(-1), term.clone()]));
    }
    match rem_left.len() {
        0 => Expr::int(0),
        1 => rem_left.remove(0),
        _ => Expr::add(rem_left),
    }
}

fn linear_slope_no_shift(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    match expr {
        Expr::Symbol(s) if s == var => Some(Rat::one()),
        Expr::Mul(items) => {
            let (mut coeff, mut seen) = (Rat::one(), false);
            for item in items {
                if matches!(item, Expr::Symbol(s) if s == var) && !seen {
                    seen = true;
                } else {
                    coeff = coeff
                        .checked_mul(&exact_eval::constant_rational(item)?)
                        .ok()?;
                }
            }
            (seen && !coeff.is_zero()).then_some(coeff)
        }
        _ => None,
    }
}

fn const_sign(expr: &Expr, depth: usize) -> Option<i8> {
    if depth > 24 {
        return None;
    }
    if let Some(ord) = m4_support::sign_of(expr) {
        return Some(match ord {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        });
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            (const_sign(&args[0], depth + 1)? > 0).then_some(1)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = exact_eval::constant_rational(&args[0])?;
            let k = deg.is_integer().then(|| deg.numer().to_i64())??;
            if k < 2 {
                return None;
            }
            let s = const_sign(&args[1], depth + 1)?;
            if k % 2 == 0 {
                (s > 0).then_some(1)
            } else {
                Some(s)
            }
        }
        Expr::Mul(items) => items
            .iter()
            .try_fold(1i8, |acc, i| Some(acc * const_sign(i, depth + 1)?)),
        Expr::Pow(b, e) => {
            let r = exact_eval::constant_rational(e)?;
            let s = const_sign(b, depth + 1)?;
            if s == 0 {
                return r.is_positive().then_some(0);
            }
            if r.is_integer() {
                let p = r.numer().to_i64()?;
                return Some(if s < 0 && p.rem_euclid(2) != 0 { -1 } else { 1 });
            }
            (s > 0).then_some(1)
        }
        _ => None,
    }
}

fn equiv_real(left: &Expr, right: &Expr, dom: &Domain) -> bool {
    trig_equiv::equivalent(left, right) || calc_deriv_equiv::equivalent_in_domain(left, right, dom)
}

pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    flatten_mul_depth(expr, out, 0);
}

fn flatten_mul_depth<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth > MAX_DOM_DEPTH {
        out.push(expr);
        return;
    }
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul_depth(item, out, depth + 1);
            }
        }
        other => out.push(other),
    }
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    flatten_add_depth(expr, out, 0);
}

fn flatten_add_depth<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth > MAX_DOM_DEPTH {
        out.push(expr);
        return;
    }
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add_depth(item, out, depth + 1);
            }
        }
        other => out.push(other),
    }
}
