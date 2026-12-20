#![forbid(unsafe_code)]
//! Independent bounded-oscillation squeeze verifier and infinity algebraic-step checks.

use crate::ast::{Constraint, Domain, Expr, FuncKind, SymbolId};
use crate::num::Rat;

use super::calc_step_support::is_zero;
use super::limit_asym_dom::{dom_asym, flatten_mul, rationalize_conjugate_inf, signed_inf};
use super::limit_param_dom::{is_defined_at_point, is_real_domain};
use super::{calc_deriv_equiv, exact_eval, limit_infinity};

const MAX_NORM_DEPTH: usize = 48;

/// Independently certifies a bounded-oscillation squeeze limit (`envelope * osc -> 0`).
pub(crate) fn certified_squeeze_zero(
    body: &Expr,
    var: &SymbolId,
    point: &Expr,
    claimed: &Expr,
    dom: &Domain,
) -> bool {
    if !is_real_domain(dom) || !is_defined_at_point(claimed, dom, 0) || !is_zero(claimed) {
        return false;
    }
    let Some(positive) = signed_inf(point) else {
        return false;
    };
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut osc_count = 0usize;
    let mut envelope = Vec::new();
    for factor in factors {
        if is_bounded_osc(factor, var, 0) {
            osc_count += 1;
        } else {
            envelope.push(factor.clone());
        }
    }
    if osc_count == 0 || envelope.is_empty() {
        return false;
    }
    let env_expr = if envelope.len() == 1 {
        envelope.remove(0)
    } else {
        Expr::mul(envelope)
    };
    let Some(term) = dom_asym(&env_expr, var, positive, 0) else {
        return false;
    };
    (term.exp_base, term.poly) < (Rat::one(), Rat::zero())
}

/// True when an expression contains an even radical/power whose radicand is provably
/// non-positive near `±inf` (e.g., `sqrt(-x)` as `x -> +inf`).
pub(crate) fn has_invalid_inf_radical(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let Some(positive) = signed_inf(point) else {
        return false;
    };
    invalid_inf_rad(expr, var, positive, 0)
}

fn invalid_inf_rad(expr: &Expr, var: &SymbolId, positive: bool, depth: usize) -> bool {
    if depth > MAX_NORM_DEPTH {
        return true;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            dom_asym(&args[0], var, positive, 0).is_some_and(|d| d.sign <= 0)
                || invalid_inf_rad(&args[0], var, positive, next)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let even = exact_eval::constant_rational(&args[0])
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64())
                .is_some_and(|k| k >= 2 && k % 2 == 0);
            (even && dom_asym(&args[1], var, positive, 0).is_some_and(|d| d.sign <= 0))
                || invalid_inf_rad(&args[1], var, positive, next)
        }
        Expr::Pow(b, e) => {
            let even = exact_eval::constant_rational(e).is_some_and(|r| {
                r.denom()
                    .checked_rem_euclid(&crate::num::Int::from_i64(2))
                    .is_ok_and(|rem| rem.is_zero())
            });
            (even && dom_asym(b, var, positive, 0).is_some_and(|d| d.sign <= 0))
                || invalid_inf_rad(b, var, positive, next)
                || invalid_inf_rad(e, var, positive, next)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => items
            .iter()
            .any(|i| invalid_inf_rad(i, var, positive, next)),
        _ => false,
    }
}

/// Independently verifies algebraic step rewrites at `±inf` (conjugates, nested-radical
/// power division, exponential base division, and root-to-fractional-power rewrites).
pub(crate) fn verify_inf_algebraic_step(
    before: &Expr,
    after: &Expr,
    var: &SymbolId,
    point: &Expr,
    dom: &Domain,
) -> bool {
    if !is_real_domain(dom) {
        return false;
    }
    let Some(positive) = signed_inf(point) else {
        return false;
    };
    if !defined_near_infinity(before, var, positive, dom, 0)
        || !defined_near_infinity(after, var, positive, dom, 0)
    {
        return false;
    }
    if super::algebraic_limits::scaled_exponentials(before, after, var) == Some(true) {
        return true;
    }
    let mut local = dom.clone();
    if positive {
        local.insert(Constraint::Positive(Expr::Symbol(var.clone())));
    } else {
        local.insert(Constraint::Negative(Expr::Symbol(var.clone())));
    }
    let b_norm = normalize_exp_ratios(before, 0);
    let a_norm = normalize_exp_ratios(after, 0);
    if calc_deriv_equiv::equivalent_in_domain(&b_norm, &a_norm, &local) {
        return true;
    }
    if let Some(rat_before) = rationalize_conjugate_inf(before, var, positive)
        && calc_deriv_equiv::equivalent_in_domain(&rat_before, after, &local)
    {
        return true;
    }
    positive && verify_nested_sqrt_scale(before, after, var, &local)
}

fn defined_near_infinity(
    expr: &Expr,
    var: &SymbolId,
    positive: bool,
    dom: &Domain,
    depth: usize,
) -> bool {
    if depth > MAX_NORM_DEPTH {
        return false;
    }
    if !expr.free_symbols().contains(var) {
        return is_defined_at_point(expr, dom, 0);
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items
            .iter()
            .all(|i| defined_near_infinity(i, var, positive, dom, next)),
        Expr::Pow(base, exp) => {
            if !defined_near_infinity(base, var, positive, dom, next)
                || !defined_near_infinity(exp, var, positive, dom, next)
            {
                return false;
            }
            let Some(r) = exact_eval::constant_rational(exp) else {
                return dom_asym(base, var, positive, 0).is_some_and(|d| d.sign > 0);
            };
            if (r.is_negative() || r.is_zero())
                && !dom_asym(base, var, positive, 0).is_some_and(|d| d.sign != 0)
            {
                return false;
            }
            let even = r
                .denom()
                .checked_rem_euclid(&crate::num::Int::from_i64(2))
                .is_ok_and(|rem| rem.is_zero());
            !even || dom_asym(base, var, positive, 0).is_some_and(|d| d.sign > 0)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            defined_near_infinity(&args[0], var, positive, dom, next)
                && dom_asym(&args[0], var, positive, 0).is_some_and(|d| d.sign > 0)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Some(k) = exact_eval::constant_rational(&args[0])
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64())
            else {
                return false;
            };
            k >= 2
                && defined_near_infinity(&args[1], var, positive, dom, next)
                && (k % 2 != 0 || dom_asym(&args[1], var, positive, 0).is_some_and(|d| d.sign > 0))
        }
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            defined_near_infinity(&args[0], var, positive, dom, next)
        }
        _ => false,
    }
}

fn verify_nested_sqrt_scale(before: &Expr, after: &Expr, var: &SymbolId, local: &Domain) -> bool {
    let x = Expr::Symbol(var.clone());
    let (Some((bn, bd)), Some((an, ad))) = (
        limit_infinity::split_quotient(before),
        limit_infinity::split_quotient(after),
    ) else {
        return false;
    };
    let (Some(bn_r), Some(bd_r), Some(an_r), Some(ad_r)) = (
        unwrap_sqrt(&bn, 0),
        unwrap_sqrt(&bd, 0),
        unwrap_sqrt(&an, 0),
        unwrap_sqrt(&ad, 0),
    ) else {
        return false;
    };
    if !dom_asym(bn_r, var, true, 0).is_some_and(|d| d.sign > 0)
        || !dom_asym(bd_r, var, true, 0).is_some_and(|d| d.sign > 0)
    {
        return false;
    }
    let lhs = scale_nested_radicand(bn_r, &x, 1, 0);
    let rhs = scale_nested_radicand(bd_r, &x, 1, 0);
    equiv_nested_sqrt(&lhs, an_r, local, 0) && equiv_nested_sqrt(&rhs, ad_r, local, 0)
}

fn equiv_nested_sqrt(a: &Expr, b: &Expr, local: &Domain, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    if calc_deriv_equiv::equivalent_in_domain(a, b, local) {
        return true;
    }
    if let (Some(u), Some(v)) = (unwrap_sqrt(a, 0), unwrap_sqrt(b, 0)) {
        return equiv_nested_sqrt(u, v, local, depth + 1);
    }
    if let (Expr::Add(xs), Expr::Add(ys)) = (a, b)
        && xs.len() == ys.len()
    {
        let mut used = vec![false; ys.len()];
        return xs.iter().all(|x| {
            for (idx, y) in ys.iter().enumerate() {
                if !used[idx] && equiv_nested_sqrt(x, y, local, depth + 1) {
                    used[idx] = true;
                    return true;
                }
            }
            false
        });
    }
    false
}

fn unwrap_sqrt(expr: &Expr, depth: usize) -> Option<&Expr> {
    if depth > MAX_NORM_DEPTH {
        return None;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        Expr::Mul(items) if items.len() == 1 => unwrap_sqrt(&items[0], depth + 1),
        Expr::Pow(base, exp) if exact_eval::constant_rational(exp).is_some_and(|r| r.is_one()) => {
            unwrap_sqrt(base, depth + 1)
        }
        Expr::Pow(base, exp)
            if exact_eval::constant_rational(exp).is_some_and(|r| {
                r.numer().to_i64() == Some(1) && r.denom().to_i64() == Some(2)
            }) =>
        {
            Some(base.as_ref())
        }
        _ => None,
    }
}

fn scale_nested_radicand(expr: &Expr, x: &Expr, power: i64, depth: usize) -> Expr {
    if depth > 12 {
        return Expr::mul(vec![expr.clone(), Expr::pow(x.clone(), Expr::int(-power))]);
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| scale_nested_radicand(i, x, power, depth + 1))
                .collect(),
        ),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Expr::func(
            FuncKind::Sqrt,
            vec![scale_nested_radicand(&args[0], x, power * 2, depth + 1)],
        ),
        _ => Expr::mul(vec![expr.clone(), Expr::pow(x.clone(), Expr::int(-power))]),
    }
}

fn normalize_exp_ratios(expr: &Expr, depth: usize) -> Expr {
    if depth > MAX_NORM_DEPTH {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Pow(base, exp) => {
            if let Some(r) = exact_eval::constant_rational(base)
                && r.is_positive()
            {
                let (e_rest, shift) = split_int_shift(exp);
                if shift != 0
                    && let Ok(sh32) = i32::try_from(shift)
                    && sh32.unsigned_abs() <= 16
                    && let Ok(pow) = r.checked_pow(sh32)
                {
                    let factor = if pow.is_integer() {
                        Expr::Int(pow.numer())
                    } else {
                        Expr::Rat(pow)
                    };
                    let core = prime_pow_expr(&r, &normalize_exp_ratios(&e_rest, next));
                    return Expr::mul(vec![factor, core]);
                }
                // Outside the exact factoring budget the shift stays in the exponent.
                return prime_pow_expr(&r, &normalize_exp_ratios(exp, next));
            }
            Expr::pow(
                normalize_exp_ratios(base, next),
                normalize_exp_ratios(exp, next),
            )
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| normalize_exp_ratios(i, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| normalize_exp_ratios(i, next))
                .collect(),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter().map(|i| normalize_exp_ratios(i, next)).collect(),
        ),
        _ => expr.clone(),
    }
}

fn split_int_shift(expr: &Expr) -> (Expr, i64) {
    let Expr::Add(items) = expr else {
        return (expr.clone(), 0);
    };
    let mut shift: i64 = 0;
    let mut rest = Vec::new();
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item)
            && r.is_integer()
            && let Some(v) = r.numer().to_i64()
        {
            let Some(sum) = shift.checked_add(v) else {
                return (expr.clone(), 0);
            };
            shift = sum;
        } else {
            rest.push(item.clone());
        }
    }
    if rest.is_empty() || shift == 0 {
        return (expr.clone(), 0);
    }
    let e = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::add(rest)
    };
    (e, shift)
}

fn prime_pow_expr(r: &Rat, exp: &Expr) -> Expr {
    let (neg_exp, inner_exp) = strip_neg_exp(exp);
    let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) else {
        return Expr::pow(Expr::Rat(r.clone()), exp.clone());
    };
    if n <= 0 || d <= 0 || n > 1_000_000 || d > 1_000_000 {
        return Expr::pow(Expr::Rat(r.clone()), exp.clone());
    }
    let sign = if neg_exp { -1_i64 } else { 1_i64 };
    let mut factors = Vec::new();
    for (p, mult) in super::exp_common_verify::factor_int(n) {
        let base_pow = Expr::pow(Expr::int(p), inner_exp.clone());
        let total = sign * mult;
        factors.push(if total == 1 {
            base_pow
        } else {
            Expr::pow(base_pow, Expr::int(total))
        });
    }
    for (p, mult) in super::exp_common_verify::factor_int(d) {
        let base_pow = Expr::pow(Expr::int(p), inner_exp.clone());
        let total = -sign * mult;
        factors.push(if total == 1 {
            base_pow
        } else {
            Expr::pow(base_pow, Expr::int(total))
        });
    }
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}

fn strip_neg_exp(exp: &Expr) -> (bool, Expr) {
    let Expr::Mul(items) = exp else {
        return (false, exp.clone());
    };
    let mut neg = false;
    let mut rest = Vec::with_capacity(items.len());
    for item in items {
        if !neg && exact_eval::constant_rational(item) == Some(Rat::from_i64(-1)) {
            neg = true;
        } else {
            rest.push(item.clone());
        }
    }
    if !neg || rest.is_empty() {
        return (false, exp.clone());
    }
    let inner = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::mul(rest)
    };
    (true, inner)
}

fn is_bounded_osc(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            is_total_real_poly(&args[0], var, 0)
        }
        Expr::Pow(base, exp) => {
            exact_eval::constant_rational(exp).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_bounded_osc(base, var, depth + 1)
        }
        _ => false,
    }
}

fn is_total_real_poly(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_total_real_poly(i, var, depth + 1))
        }
        Expr::Pow(base, exp) => {
            exact_eval::constant_rational(exp).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_total_real_poly(base, var, depth + 1)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn large_exponent_shifts_cannot_disappear_in_ratios() {
        let x = Expr::sym("x");
        let power = |e| Expr::pow(Expr::int(2), e);
        let ratio = |e| Expr::mul(vec![power(e), Expr::pow(power(x.clone()), Expr::int(-1))]);
        for offset in [17, -17, i64::MAX] {
            let before = ratio(Expr::add(vec![x.clone(), Expr::int(offset)]));
            let after = ratio(x.clone());
            assert!(!verify_inf_algebraic_step(
                &before,
                &after,
                &SymbolId::new("x"),
                &Expr::infinity(),
                &Domain::real()
            ));
        }
    }
}
