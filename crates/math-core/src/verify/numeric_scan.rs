//! Structural and numerical interior-discontinuity scanning for definite integrals.

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::numeric_eval::{approximate_rat, eval_at, numeric_value, rat_to_f64_opt};
use super::sturm;

const MAX_WALK_DEPTH: usize = 64;
const SCAN_POINTS: usize = 64;
const BLOWUP: f64 = 1e7;
const UNBOUNDED_SCAN_SPAN: f64 = 200.0;

struct Bounds {
    low: f64,
    high: f64,
    low_rat: Option<Rat>,
    high_rat: Option<Rat>,
}

enum BoundEnd<'a> {
    NegInf,
    PosInf,
    Finite(&'a Expr, f64),
}

/// Checks for an interior discontinuity using float bounds.
pub(crate) fn has_interior_discontinuity(integrand: &Expr, var: &SymbolId, a: f64, b: f64) -> bool {
    let (low, high) = if a <= b { (a, b) } else { (b, a) };
    if !low.is_finite() || !high.is_finite() {
        return walk(integrand, var, None, 0);
    }
    match (approximate_rat(low, true), approximate_rat(high, false)) {
        (Some(low_rat), Some(high_rat)) => scan(
            integrand,
            var,
            Bounds {
                low,
                high,
                low_rat: Some(low_rat),
                high_rat: Some(high_rat),
            },
        ),
        _ => true,
    }
}

/// Checks for an interior discontinuity, preserving exact rational bounds when
/// `lower`/`upper` are exact literals and scanning unbounded rays over the true ray.
pub(crate) fn has_interior_discontinuity_for(
    integrand: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> bool {
    let (a, b) = (numeric_value(lower), numeric_value(upper));
    if a.is_none() || b.is_none() {
        return scan_unbounded(integrand, var, lower, upper, a, b);
    }
    let (low, high, low_expr, high_expr) = match (a, b) {
        (Some(a), Some(b)) if a <= b => (a, b, lower, upper),
        (Some(a), Some(b)) => (b, a, upper, lower),
        _ => return true,
    };
    let (Some(low_rat), Some(high_rat)) = (
        endpoint_rat(low_expr, low, true),
        endpoint_rat(high_expr, high, false),
    ) else {
        return true;
    };
    scan(
        integrand,
        var,
        Bounds {
            low,
            high,
            low_rat: Some(low_rat),
            high_rat: Some(high_rat),
        },
    )
}

fn classify_end<'a>(expr: &'a Expr, val: Option<f64>) -> Option<BoundEnd<'a>> {
    if expr.is_neg_infinity() {
        Some(BoundEnd::NegInf)
    } else if expr.is_pos_infinity() {
        Some(BoundEnd::PosInf)
    } else {
        Some(BoundEnd::Finite(expr, val?))
    }
}

fn scan_unbounded(
    integrand: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
    a: Option<f64>,
    b: Option<f64>,
) -> bool {
    let (Some(e1), Some(e2)) = (classify_end(lower, a), classify_end(upper, b)) else {
        return true;
    };
    let (win_low, win_high, low_rat, high_rat) = match (e1, e2) {
        (BoundEnd::Finite(e, v), BoundEnd::PosInf) | (BoundEnd::PosInf, BoundEnd::Finite(e, v)) => {
            let Some(r) = endpoint_rat(e, v, true) else {
                return true;
            };
            (v, v + UNBOUNDED_SCAN_SPAN, Some(r), None)
        }
        (BoundEnd::NegInf, BoundEnd::Finite(e, v)) | (BoundEnd::Finite(e, v), BoundEnd::NegInf) => {
            let Some(r) = endpoint_rat(e, v, false) else {
                return true;
            };
            (v - UNBOUNDED_SCAN_SPAN, v, None, Some(r))
        }
        (BoundEnd::NegInf, BoundEnd::PosInf) | (BoundEnd::PosInf, BoundEnd::NegInf) => {
            (-UNBOUNDED_SCAN_SPAN, UNBOUNDED_SCAN_SPAN, None, None)
        }
        _ => return true,
    };
    let bounds = Bounds {
        low: win_low,
        high: win_high,
        low_rat,
        high_rat,
    };
    walk(integrand, var, Some(&bounds), 0) || blowup_scan(integrand, var, win_low, win_high)
}

fn endpoint_rat(expr: &Expr, value: f64, low: bool) -> Option<Rat> {
    match expr {
        Expr::Int(integer) => Some(Rat::from_int(integer.clone())),
        Expr::Rat(rational) => Some(rational.clone()),
        _ => approximate_rat(value, low),
    }
}

fn scan(integrand: &Expr, var: &SymbolId, bounds: Bounds) -> bool {
    if let (Some(lo), Some(hi)) = (&bounds.low_rat, &bounds.high_rat)
        && lo >= hi
    {
        return false;
    }
    if is_entire(integrand, 0) {
        return false;
    }
    walk(integrand, var, Some(&bounds), 0) || blowup_scan(integrand, var, bounds.low, bounds.high)
}

/// True when `expr` is structurally guaranteed to be entire (smooth everywhere on R).
fn is_entire(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_WALK_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E)
        | Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(|i| is_entire(i, next)),
        Expr::Pow(base, exp) => {
            if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)) {
                return is_entire(exp, next);
            }
            matches!(exp.as_ref(), Expr::Int(v) if v.is_positive()) && is_entire(base, next)
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Atan
            | FuncKind::Asinh
            | FuncKind::Erf
            | FuncKind::Si
            | FuncKind::FresnelS
            | FuncKind::FresnelC,
            args,
        ) => args.len() == 1 && is_entire(&args[0], next),
        _ => false,
    }
}

fn blowup_scan(integrand: &Expr, var: &SymbolId, low: f64, high: f64) -> bool {
    (1..SCAN_POINTS).any(|step| {
        let x = low + (high - low) * (step as f64) / (SCAN_POINTS as f64);
        !matches!(eval_at(integrand, var, x), Some(value) if value.abs() <= BLOWUP)
    })
}

fn walk(expr: &Expr, var: &SymbolId, bounds: Option<&Bounds>, depth: usize) -> bool {
    if depth > MAX_WALK_DEPTH {
        return true;
    }
    let next = depth + 1;
    match expr {
        Expr::Pow(base, exponent) => {
            let risky_exp = match super::exact_eval::constant_rational(exponent) {
                Some(r) => {
                    !r.is_positive()
                        || (!r.is_integer()
                            && r.denom()
                                .checked_rem_euclid(&crate::num::Int::from_i64(2))
                                .map_or(true, |rem| rem.is_zero()))
                }
                None => true,
            };
            (risky_exp && root_guard(base, var, bounds))
                || walk(base, var, bounds, next)
                || walk(exponent, var, bounds, next)
        }
        Expr::Func(kind, args) => {
            let first = args.first();
            let hit = match kind {
                FuncKind::Ln
                | FuncKind::Log10
                | FuncKind::Log
                | FuncKind::Sqrt
                | FuncKind::Sign
                | FuncKind::Coth
                | FuncKind::Csch => first.is_some_and(|arg| root_guard(arg, var, bounds)),
                FuncKind::Root => matches!(args.as_slice(), [degree, radicand]
                    if matches!(degree, Expr::Int(value)
                        if value.to_i64().is_some_and(|n| n % 2 == 0))
                    && root_guard(radicand, var, bounds)),
                FuncKind::Tan | FuncKind::Sec => first
                    .is_some_and(|arg| trig_guard(arg, var, bounds, std::f64::consts::FRAC_PI_2)),
                FuncKind::Cot | FuncKind::Csc => {
                    first.is_some_and(|arg| trig_guard(arg, var, bounds, 0.0))
                }
                FuncKind::Mixed => matches!(args.as_slice(), [_, _, den]
                    if root_guard(den, var, bounds)),
                _ => false,
            };
            hit || args.iter().any(|arg| walk(arg, var, bounds, next))
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| walk(item, var, bounds, next))
        }
        Expr::Rel(_, left, right) => {
            walk(left, var, bounds, next) || walk(right, var, bounds, next)
        }
        _ => false,
    }
}

fn root_guard(expr: &Expr, var: &SymbolId, bounds: Option<&Bounds>) -> bool {
    root_guard_depth(expr, var, bounds, 0)
}

fn root_guard_depth(expr: &Expr, var: &SymbolId, bounds: Option<&Bounds>, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    if let Expr::Mul(items) = expr {
        return items
            .iter()
            .any(|item| root_guard_depth(item, var, bounds, depth + 1));
    }
    // Unwrap positive rational powers `u^q` (`u^q = 0 <=> u = 0`) so `ln(x)^3` does not
    // underflow below `1e-9` near an endpoint zero and `(x^2-1)^(4/5)` uses exact Sturm.
    let mut base = expr;
    while let Expr::Pow(inner, exp) = base {
        if super::exact_eval::constant_rational(exp).is_some_and(|r| r.is_positive()) {
            base = inner;
        } else {
            break;
        }
    }
    if let Ok(Some(poly)) = UniPoly::from_expr(base, var) {
        if poly.degree().is_none_or(|degree| degree == 0) {
            return false;
        }
        return poly_has_root_in(&poly, bounds);
    }
    // Non-polynomial denominator/argument (e.g., e^x - 1): detect interior zeros via IVT sign change.
    let Some(bounds) = bounds else {
        return false;
    };
    has_interior_sign_change(base, var, bounds.low, bounds.high)
}

fn poly_has_root_in(poly: &UniPoly, bounds: Option<&Bounds>) -> bool {
    let Some(bounds) = bounds else {
        return sturm::real_root_count(poly).map_or(true, |count| count > 0);
    };
    match (&bounds.low_rat, &bounds.high_rat) {
        (Some(lo), Some(hi)) => {
            sturm::real_root_count_in(poly, lo, hi).map_or(true, |count| count > 0)
        }
        (Some(lo), None) => {
            let Some(bound) = cauchy_root_bound(poly) else {
                return true;
            };
            let hi = bound.max(lo.checked_add(&Rat::one()).unwrap_or_else(|_| lo.clone()));
            sturm::real_root_count_in(poly, lo, &hi).map_or(true, |count| count > 0)
        }
        (None, Some(hi)) => {
            let Some(bound) = cauchy_root_bound(poly) else {
                return true;
            };
            let neg_bound = bound.neg_val();
            let lo = neg_bound.min(hi.checked_sub(&Rat::one()).unwrap_or_else(|_| hi.clone()));
            sturm::real_root_count_in(poly, &lo, hi).map_or(true, |count| count > 0)
        }
        (None, None) => sturm::real_root_count(poly).map_or(true, |count| count > 0),
    }
}

fn rat_abs(r: &Rat) -> Rat {
    if r.is_negative() {
        r.neg_val()
    } else {
        r.clone()
    }
}

/// Strict Cauchy upper bound `2 + max_{i < n} |a_i / a_n|` exceeding every real root of `poly`.
fn cauchy_root_bound(poly: &UniPoly) -> Option<Rat> {
    let deg = poly.degree()?;
    let lead = rat_abs(&poly.coeff(deg));
    if lead.is_zero() {
        return None;
    }
    let mut max_ratio = Rat::zero();
    for i in 0..deg {
        let r = rat_abs(&poly.coeff(i)).checked_div(&lead).ok()?;
        if r > max_ratio {
            max_ratio = r;
        }
    }
    max_ratio.checked_add(&Rat::from_i64(2)).ok()
}

fn has_interior_sign_change(expr: &Expr, var: &SymbolId, low: f64, high: f64) -> bool {
    let eps = (high - low).min(1.0) * 1e-3;
    let mut xs = Vec::with_capacity(SCAN_POINTS + 1);
    xs.push(low + eps);
    for step in 1..SCAN_POINTS {
        xs.push(low + (high - low) * (step as f64) / (SCAN_POINTS as f64));
    }
    xs.push(high - eps);
    let mut prev: Option<f64> = None;
    for x in xs {
        let Some(val) = eval_at(expr, var, x) else {
            continue;
        };
        if val.abs() <= 1e-9 {
            return true;
        }
        if let Some(last) = prev
            && last * val < 0.0
        {
            return true;
        }
        prev = Some(val);
    }
    false
}

fn trig_guard(expr: &Expr, var: &SymbolId, bounds: Option<&Bounds>, phase: f64) -> bool {
    if !expr.free_symbols().contains(var) {
        return false;
    }
    let Some(bounds) = bounds else {
        return true;
    };
    let Ok(Some(poly)) = UniPoly::from_expr(expr, var) else {
        return true;
    };
    if poly.degree().is_none_or(|d| d == 0) {
        return false;
    }
    if poly.degree() != Some(1) {
        return true;
    }
    if bounds.low_rat.is_none() || bounds.high_rat.is_none() {
        return true;
    }
    let (Some(slope), Some(intercept)) = (
        rat_to_f64_opt(&poly.coeff(1)),
        rat_to_f64_opt(&poly.coeff(0)),
    ) else {
        return true;
    };
    if slope == 0.0 {
        return true;
    }
    let (u_lo, u_hi) = if slope > 0.0 {
        (
            slope * bounds.low + intercept,
            slope * bounds.high + intercept,
        )
    } else {
        (
            slope * bounds.high + intercept,
            slope * bounds.low + intercept,
        )
    };
    let period = std::f64::consts::PI;
    let first = ((u_lo - phase) / period).ceil();
    let last = ((u_hi - phase) / period).floor();
    if !first.is_finite()
        || !last.is_finite()
        || u_lo.abs() > 1e12
        || u_hi.abs() > 1e12
        || first.abs() > 1e12
        || last.abs() > 1e12
        || last - first > 1000.0
    {
        return true;
    }
    (first as i64..=last as i64).any(|index| {
        let x = (phase + (index as f64) * period - intercept) / slope;
        x > bounds.low && x < bounds.high
    })
}
