//! Prime-vector utilities and generalized common-base product reduction for exponential equations.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::log_eq_ext::normalized_log_parts;
use super::poly_extract::rat_expr;
use super::transcendental_eq::const_rational;

pub(super) fn eval_const_rat(expr: &Expr) -> Option<Rat> {
    if let Some(r) = const_rational(expr) {
        return Some(r);
    }
    match expr {
        Expr::Pow(b, e) => {
            let Expr::Int(k) = e.as_ref() else {
                return None;
            };
            let exp = i32::try_from(k.to_i64()?).ok()?;
            (-8..=8)
                .contains(&exp)
                .then(|| eval_const_rat(b)?.checked_pow(exp).ok())
                .flatten()
        }
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |a, x| a.checked_mul(&eval_const_rat(x)?).ok()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |a, x| a.checked_add(&eval_const_rat(x)?).ok()),
        _ => None,
    }
}

pub(super) fn has_var_exp(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(b, e) => {
            (e.free_symbols().contains(var) && b.free_symbols().is_empty())
                || has_var_exp(b, var)
                || has_var_exp(e, var)
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().any(|x| has_var_exp(x, var)),
        Expr::Rel(_, a, b) => has_var_exp(a, var) || has_var_exp(b, var),
        _ => false,
    }
}

fn factor_pos_int(mut n: i64) -> Option<Vec<(i64, i64)>> {
    if n <= 0 {
        return None;
    }
    // Retain every prime factor of constants in the independent
    // verifier's range, including a large prime remaining after trial division.
    let max_tail = if n <= 10_000_000 { n } else { 10_000 };
    let mut out = Vec::new();
    let mut d = 2i64;
    while d * d <= n && d <= 10_000 {
        let mut c = 0i64;
        while n % d == 0 {
            n /= d;
            c += 1;
        }
        if c > 0 {
            out.push((d, c));
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        if n > max_tail {
            return None;
        }
        out.push((n, 1));
    }
    Some(out)
}

pub(super) fn rat_prime_vec(r: &Rat) -> Option<BTreeMap<i64, Rat>> {
    if !r.is_positive() {
        return None;
    }
    let mut out = BTreeMap::new();
    for (p, m) in factor_pos_int(r.numer().to_i64()?)? {
        out.insert(p, Rat::from_i64(m));
    }
    for (p, m) in factor_pos_int(r.denom().to_i64()?)? {
        let cur = out.get(&p).cloned().unwrap_or_else(Rat::zero);
        let next = cur.checked_sub(&Rat::from_i64(m)).ok()?;
        if next.is_zero() {
            out.remove(&p);
        } else {
            out.insert(p, next);
        }
    }
    Some(out)
}

pub(super) fn scale_vec(vec: &BTreeMap<i64, Rat>, factor: &Rat) -> Option<BTreeMap<i64, Rat>> {
    let mut out = BTreeMap::new();
    for (p, v) in vec {
        let next = v.checked_mul(factor).ok()?;
        if !next.is_zero() {
            out.insert(*p, next);
        }
    }
    Some(out)
}

pub(super) fn add_scaled_vec(
    target: &mut BTreeMap<i64, Rat>,
    src: &BTreeMap<i64, Rat>,
    scale: &Rat,
) -> Option<()> {
    for (p, m) in src {
        let delta = m.checked_mul(scale).ok()?;
        let next = target
            .get(p)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(&delta)
            .ok()?;
        if next.is_zero() {
            target.remove(p);
        } else {
            target.insert(*p, next);
        }
    }
    Some(())
}

pub(super) fn vec_ratio(v: &BTreeMap<i64, Rat>, unit: &BTreeMap<i64, Rat>) -> Option<Rat> {
    // The empty prime vector is 1. Its logarithm cannot be a denominator,
    // even when the argument is also 1.
    let (p0, u0) = unit.iter().next()?;
    if v.is_empty() {
        return Some(Rat::zero());
    }
    let ratio = v.get(p0)?.checked_div(u0).ok()?;
    for (p, u) in unit {
        if v.get(p)? != &u.checked_mul(&ratio).ok()? {
            return None;
        }
    }
    (v.len() == unit.len()).then_some(ratio)
}

pub(super) fn vec_to_const_rat(vec: &BTreeMap<i64, Rat>) -> Option<Rat> {
    let mut acc = Rat::one();
    for (p, e) in vec {
        let ei = i32::try_from(e.is_integer().then(|| e.numer().to_i64()).flatten()?).ok()?;
        if !(-12..=12).contains(&ei) {
            return None;
        }
        acc = acc
            .checked_mul(&Rat::from_i64(*p).checked_pow(ei).ok()?)
            .ok()?;
    }
    Some(acc)
}

pub(super) fn const_base_primes(expr: &Expr) -> Option<BTreeMap<i64, Rat>> {
    if let Some(r) = eval_const_rat(expr) {
        return rat_prime_vec(&r);
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            scale_vec(&const_base_primes(&args[0])?, &half)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_rat(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=12).contains(&n))?;
            let inv = Rat::new(Int::one(), Int::from_i64(n)).ok()?;
            scale_vec(&const_base_primes(&args[1])?, &inv)
        }
        _ => None,
    }
}

pub(super) fn poly_const_ratio(a: &UniPoly, b: &UniPoly) -> Option<Rat> {
    let deg = b.degree()?;
    if a.degree() != Some(deg) {
        return None;
    }
    let ratio = a.coeff(deg).checked_div(&b.coeff(deg)).ok()?;
    (0..=deg)
        .all(|k| {
            b.coeff(k)
                .checked_mul(&ratio)
                .ok()
                .is_some_and(|v| v == a.coeff(k))
        })
        .then_some(ratio)
}

pub(super) fn prime_terms(left: &Expr, right: &Expr) -> Option<BTreeMap<i64, Vec<Expr>>> {
    let mut map = BTreeMap::new();
    decompose_exp_product(left, &Expr::int(1), &mut map)?;
    decompose_exp_product(right, &Expr::int(-1), &mut map)?;
    Some(map)
}

fn decompose_exp_product(
    expr: &Expr,
    scale: &Expr,
    map: &mut BTreeMap<i64, Vec<Expr>>,
) -> Option<()> {
    if let Some(r) = eval_const_rat(expr) {
        for (p, m) in rat_prime_vec(&r)? {
            map.entry(p)
                .or_default()
                .push(Expr::mul(vec![rat_expr(&m), scale.clone()]));
        }
        return Some(());
    }
    match expr {
        Expr::Mul(xs) => xs
            .iter()
            .try_for_each(|item| decompose_exp_product(item, scale, map)),
        Expr::Pow(b, e) => {
            decompose_exp_product(b, &Expr::mul(vec![scale.clone(), e.as_ref().clone()]), map)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => decompose_exp_product(
            &args[0],
            &Expr::mul(vec![Expr::rat(1, 2), scale.clone()]),
            map,
        ),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = eval_const_rat(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=12).contains(&n))?;
            decompose_exp_product(
                &args[1],
                &Expr::mul(vec![Expr::rat(1, n), scale.clone()]),
                map,
            )
        }
        _ => None,
    }
}

fn normalize_log_power_arg(expr: &Expr, positive_var: Option<&SymbolId>) -> Expr {
    let Some(var) = positive_var else {
        return expr.clone();
    };
    match expr {
        Expr::Func(kind @ (FuncKind::Log | FuncKind::Log10 | FuncKind::Ln), args) => {
            if let Some(Expr::Pow(base, exp)) = args.first()
                && matches!(base.as_ref(),Expr::Symbol(x) if x==var)
                && let Some(k) = eval_const_rat(exp)
                    .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                    .filter(|&k| (2..=4).contains(&k))
            {
                let mut new_args = args.clone();
                new_args[0] = base.as_ref().clone();
                return Expr::mul(vec![Expr::int(k), Expr::func(*kind, new_args)]);
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| normalize_log_power_arg(x, positive_var))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| normalize_log_power_arg(x, positive_var))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

pub(super) fn has_bare_var_log(expr: &Expr, var: &SymbolId) -> bool {
    if let Some((arg, _)) = normalized_log_parts(expr)
        && matches!(arg, Expr::Symbol(s) if s == var)
    {
        return true;
    }
    expr.any_child(|c| has_bare_var_log(c, var))
}

fn proportional(a: &Expr, b: &Expr) -> Option<()> {
    let coefficients = |expr| {
        let terms = match crate::canon::canon_expand(expr).ok()? {
            Expr::Add(xs) => xs,
            single => vec![single],
        };
        let mut terms = crate::canon::sum_coefficients(terms).ok()?;
        terms.retain(|_, v| !v.is_zero());
        Some(terms)
    };
    let (a, b) = (coefficients(a)?, coefficients(b)?);
    let (term, divisor) = b.first_key_value()?;
    let ratio = a.get(term)?.checked_div(divisor).ok()?;
    (a.len() == b.len()
        && b.iter().all(|(term, coeff)| {
            coeff
                .checked_mul(&ratio)
                .is_ok_and(|v| a.get(term) == Some(&v))
        }))
    .then_some(())
}

pub(super) fn try_common_base_nonpoly(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Expr> {
    let bare_log = has_bare_var_log(left, var) || has_bare_var_log(right, var);
    let mut first = None;
    for terms in prime_terms(left, right)?.into_values() {
        let sum = Expr::add(terms);
        let c = canon(&normalize_log_power_arg(&sum, bare_log.then_some(var))).ok()?;
        if matches!(c, Expr::Int(ref v) if v.is_zero()) {
            continue;
        }
        if let Some(ref pivot) = first {
            proportional(&c, pivot)?;
        } else {
            first = Some(c);
        }
    }
    let exponent = first?;
    exponent
        .free_symbols()
        .contains(var)
        .then(|| Expr::rel(RelOp::Eq, exponent, Expr::int(0)))
}
