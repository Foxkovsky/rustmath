#![forbid(unsafe_code)]
//! Independent symbolic finite L'Hôpital verification for parametric and shifted-trig limits.
//!
//! Strictly Real-domain only (never leaks into Complex), never uses
//! floating-point tolerances, and enforces explicit domain guards for symbolic
//! denominators, symbolic exponential bases, one-sided radicals, and `claimed`.

use crate::ast::{Domain, Expr, FuncKind, LimitDir, SymbolId};

use super::calc_step_support::is_zero;
use super::calc_support::Ctx;
use super::limit_param_dom::{
    MAX_SIMPLIFY_DEPTH, eval_defined_at_point, is_defined_at_point, is_real_domain, proven_nonzero,
    proven_positive, radicands_valid_near_point, simplify_defined_point_expr,
};
use super::{calc_deriv_equiv, diff, eval, limit_infinity, trig_equiv};

const MAX_LHOPITAL_ROUNDS: usize = 4;

/// Verifies a finite symbolic limit (including free parameters and exact trig points)
/// using independent L'Hôpital differentiation and explicit domain-guard checks.
pub(crate) fn symbolic_lhopital(
    ctx: &Ctx<'_>,
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    claimed: &Expr,
) -> bool {
    let dom = ctx.active_domain;
    if !is_real_domain(dom)
        || point.is_pos_infinity()
        || point.is_neg_infinity()
        || contains_nonsmooth(body, 0)
        || !is_defined_at_point(claimed, dom, 0)
        || !radicands_valid_near_point(body, var, point, dir, dom, 0)
        || !symbolic_bases_valid(body, var, point, dom, 0)
    {
        return false;
    }
    let normalized = rewrite_zero_times_inf(body, var, point, dom).unwrap_or_else(|| body.clone());
    lhopital_rounds(&normalized, var, point, claimed, dom, 0)
}

/// Checks whether `(num, den)` is a symbolic `0/0` indeterminate form at `point`.
pub(crate) fn step_indeterminate(
    num: &Expr,
    den: &Expr,
    var: &SymbolId,
    point: &Expr,
    dom: &Domain,
) -> bool {
    if !is_real_domain(dom) || point.is_pos_infinity() || point.is_neg_infinity() {
        return false;
    }
    is_zero_at_point(num, var, point, dom) && is_zero_at_point(den, var, point, dom)
}

fn lhopital_rounds(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
    dom: &Domain,
    round: usize,
) -> bool {
    if round >= MAX_LHOPITAL_ROUNDS {
        return false;
    }
    let Some((num, den)) = limit_infinity::split_quotient(body) else {
        return false;
    };
    if !is_zero_at_point(&num, var, point, dom) || !is_zero_at_point(&den, var, point, dom) {
        return false;
    }
    let (Ok(top), Ok(bottom)) = (
        diff::differentiate(&num, var),
        diff::differentiate(&den, var),
    ) else {
        return false;
    };
    if is_zero(&bottom) {
        return false;
    }
    if let (Some(top_at), Some(bot_at)) = (
        eval_defined_at_point(&top, var, point, dom),
        eval_defined_at_point(&bottom, var, point, dom),
    ) && proven_nonzero(&bot_at, dom, 0)
    {
        let ratio = Expr::mul(vec![top_at, Expr::pow(bot_at, Expr::int(-1))]);
        if let Some(simplified) = simplify_defined_point_expr(&ratio, dom, 0)
            && equiv_in_real(&simplified, claimed, dom)
        {
            return true;
        }
    }
    let quotient = Expr::mul(vec![top, Expr::pow(bottom, Expr::int(-1))]);
    lhopital_rounds(&quotient, var, point, claimed, dom, round + 1)
}

/// Rewrites `u * tan(v)` -> `(u * sin(v)) / cos(v)` (or `cot` twin) when `v(point)` hits a pole.
fn rewrite_zero_times_inf(body: &Expr, var: &SymbolId, point: &Expr, dom: &Domain) -> Option<Expr> {
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut changed = false;
    let mut out = Vec::with_capacity(items.len() + 1);
    for item in items {
        match item {
            Expr::Func(FuncKind::Tan, args) if args.len() == 1 => {
                let cos_arg = Expr::func(FuncKind::Cos, vec![args[0].clone()]);
                if is_zero_at_point(&cos_arg, var, point, dom) {
                    changed = true;
                    out.push(Expr::func(FuncKind::Sin, vec![args[0].clone()]));
                    out.push(Expr::pow(cos_arg, Expr::int(-1)));
                    continue;
                }
            }
            Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
                let sin_arg = Expr::func(FuncKind::Sin, vec![args[0].clone()]);
                if is_zero_at_point(&sin_arg, var, point, dom) {
                    changed = true;
                    out.push(Expr::func(FuncKind::Cos, vec![args[0].clone()]));
                    out.push(Expr::pow(sin_arg, Expr::int(-1)));
                    continue;
                }
            }
            _ => {}
        }
        out.push(item.clone());
    }
    changed.then(|| Expr::mul(out))
}

fn is_zero_at_point(expr: &Expr, var: &SymbolId, point: &Expr, dom: &Domain) -> bool {
    let Some(sub) = eval_defined_at_point(expr, var, point, dom) else {
        return false;
    };
    equiv_in_real(&sub, &Expr::int(0), dom)
}

fn equiv_in_real(left: &Expr, right: &Expr, dom: &Domain) -> bool {
    if !is_real_domain(dom) {
        return false;
    }
    eval::eval_diff_is_zero(left, right)
        || trig_equiv::equivalent(left, right)
        || calc_deriv_equiv::equivalent_in_domain(left, right, dom)
        || exact_pos_power_equiv(left, right)
}

/// Ensures every symbolic exponential base `b^e(var)` has `b > 0` covered by `dom`.
fn symbolic_bases_valid(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dom: &Domain,
    depth: usize,
) -> bool {
    if depth > MAX_SIMPLIFY_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Pow(base, exp) => {
            if exp.free_symbols().contains(var)
                || (!exp.free_symbols().is_empty() && base.free_symbols().contains(var))
            {
                let Some(b_at) = eval_defined_at_point(base, var, point, dom) else {
                    return false;
                };
                if !proven_positive(&b_at, dom, 0) {
                    return false;
                }
            }
            symbolic_bases_valid(base, var, point, dom, next)
                && symbolic_bases_valid(exp, var, point, dom, next)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => items
            .iter()
            .all(|e| symbolic_bases_valid(e, var, point, dom, next)),
        _ => true,
    }
}

fn contains_nonsmooth(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_SIMPLIFY_DEPTH {
        return true;
    }
    matches!(expr, Expr::Func(FuncKind::Abs | FuncKind::Sign, _))
        || expr.any_child(|child| contains_nonsmooth(child, depth + 1))
}

type PrimePow = (
    crate::num::Rat,
    std::collections::BTreeMap<i64, crate::num::Rat>,
);

fn exact_pos_power_equiv(left: &Expr, right: &Expr) -> bool {
    let (Some(a), Some(b)) = (eval_prime_pow(left, 0), eval_prime_pow(right, 0)) else {
        return false;
    };
    a == b
}

fn eval_prime_pow(expr: &Expr, depth: usize) -> Option<PrimePow> {
    use crate::num::{Int, Rat};
    use std::collections::BTreeMap;
    if depth > 32 || !expr.free_symbols().is_empty() {
        return None;
    }
    let next = depth + 1;
    if let Some(r) = super::exact_eval::constant_rational(expr) {
        return rat_to_prime_pow(&r);
    }
    match expr {
        Expr::Mul(items) => items
            .iter()
            .try_fold((Rat::one(), BTreeMap::new()), |acc, i| {
                mul_prime_pow(&acc, &eval_prime_pow(i, next)?)
            }),
        Expr::Add(items) => add_prime_pows(items, next),
        Expr::Pow(b, e) => {
            let r = super::exact_eval::constant_rational(e)?;
            let (sign, exps) = eval_prime_pow(b, next)?;
            pow_prime_pow(sign, exps, &r)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let (sign, exps) = eval_prime_pow(&args[0], next)?;
            pow_prime_pow(sign, exps, &Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = super::exact_eval::constant_rational(&args[0])?;
            let k = deg.is_integer().then(|| deg.numer().to_i64())??;
            if k < 2 {
                return None;
            }
            let (sign, exps) = eval_prime_pow(&args[1], next)?;
            pow_prime_pow(sign, exps, &Rat::new(Int::one(), Int::from_i64(k)).ok()?)
        }
        _ => None,
    }
}

fn add_prime_pows(items: &[Expr], depth: usize) -> Option<PrimePow> {
    use crate::num::Rat;
    let mut terms: Vec<PrimePow> = Vec::with_capacity(items.len());
    for item in items {
        terms.push(eval_prime_pow(item, depth)?);
    }
    let first = terms.first()?.clone();
    let mut sum = Rat::zero();
    for (c, exps) in terms {
        if exps != first.1 {
            return None;
        }
        sum = sum.checked_add(&c).ok()?;
    }
    let (mut c_norm, mut e_norm) = rat_to_prime_pow(&sum)?;
    if !c_norm.is_zero() {
        for (p, e) in first.1 {
            let slot = e_norm.entry(p).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&e).ok()?;
        }
        e_norm.retain(|_, v| !v.is_zero());
        c_norm = if c_norm.is_negative() {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
    }
    Some((c_norm, e_norm))
}

fn rat_to_prime_pow(r: &crate::num::Rat) -> Option<PrimePow> {
    use crate::num::Rat;
    use std::collections::BTreeMap;
    if r.is_zero() {
        return Some((Rat::zero(), BTreeMap::new()));
    }
    let sign = if r.is_negative() {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    let mut exps = BTreeMap::new();
    factor_pos_i64(r.numer().abs().to_i64()?, 1, &mut exps)?;
    factor_pos_i64(r.denom().to_i64()?, -1, &mut exps)?;
    exps.retain(|_, v| !v.is_zero());
    Some((sign, exps))
}

fn factor_pos_i64(
    mut n: i64,
    sign: i64,
    out: &mut std::collections::BTreeMap<i64, crate::num::Rat>,
) -> Option<()> {
    use crate::num::Rat;
    if n <= 0 || n > 1_000_000_000 {
        return None;
    }
    let mut p = 2i64;
    while p.saturating_mul(p) <= n {
        while n % p == 0 {
            let slot = out.entry(p).or_insert_with(Rat::zero);
            *slot = slot.checked_add(&Rat::from_i64(sign)).ok()?;
            n /= p;
        }
        p = if p == 2 { 3 } else { p + 2 };
    }
    if n > 1 {
        let slot = out.entry(n).or_insert_with(Rat::zero);
        *slot = slot.checked_add(&Rat::from_i64(sign)).ok()?;
    }
    Some(())
}

fn mul_prime_pow(a: &PrimePow, b: &PrimePow) -> Option<PrimePow> {
    use crate::num::Rat;
    use std::collections::BTreeMap;
    if a.0.is_zero() || b.0.is_zero() {
        return Some((Rat::zero(), BTreeMap::new()));
    }
    let sign = a.0.checked_mul(&b.0).ok()?;
    let mut exps = a.1.clone();
    for (p, e) in &b.1 {
        let slot = exps.entry(*p).or_insert_with(Rat::zero);
        *slot = slot.checked_add(e).ok()?;
    }
    exps.retain(|_, v| !v.is_zero());
    Some((sign, exps))
}

fn pow_prime_pow(
    sign: crate::num::Rat,
    exps: std::collections::BTreeMap<i64, crate::num::Rat>,
    r: &crate::num::Rat,
) -> Option<PrimePow> {
    use crate::num::Rat;
    use std::collections::BTreeMap;
    if sign.is_zero() {
        return r.is_positive().then(|| (Rat::zero(), BTreeMap::new()));
    }
    if sign.is_negative() && !r.is_integer() {
        return None;
    }
    let out_sign = if sign.is_negative() && r.numer().to_i64()?.rem_euclid(2) != 0 {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    let mut out = BTreeMap::new();
    for (p, e) in exps {
        let scaled = e.checked_mul(r).ok()?;
        if !scaled.is_zero() {
            out.insert(p, scaled);
        }
    }
    Some((out_sign, out))
}
