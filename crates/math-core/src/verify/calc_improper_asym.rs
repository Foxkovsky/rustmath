//! Exact asymptotic-zero certificates for improper integral endpoints
//! (`e^(-c*x) * B(x) -> 0` as `x -> +inf` and `c * x^p * (ln x)^k -> 0` as `x -> 0+`).

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, LimitDir, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::calc_improper_verify::approaches_positive;
use super::calc_support::IntegralParts;
use super::{diff, domain_check, eval, exact_eval, m4_support, numeric_eval, trig_equiv_angles};

/// Certifies `e^(-c*x) * B(x) -> 0` as `x -> +inf` where `c > 0` and `B(x)` is bounded
/// (combinations of constants and `sin`/`cos` of total real polynomials).
pub(super) fn is_damped_exp_trig_zero(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    let mut has_decay = false;
    for item in items {
        if is_decaying_exp(item, var) {
            has_decay = true;
        } else if !is_bounded_trig(item, var, 0) {
            return false;
        }
    }
    has_decay
}

fn is_decaying_exp(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Pow(base, exp) = expr else {
        return false;
    };
    let exponent = if matches!(base.as_ref(), Expr::Const(MathConst::E)) {
        exp.as_ref().clone()
    } else if let Expr::Pow(inner, inner_exp) = base.as_ref()
        && matches!(inner.as_ref(), Expr::Const(MathConst::E))
        && let Some(outer) = exact_eval::constant_rational(exp)
    {
        Expr::mul(vec![
            if outer.is_integer() {
                Expr::Int(outer.numer())
            } else {
                Expr::Rat(outer)
            },
            inner_exp.as_ref().clone(),
        ])
    } else {
        return false;
    };
    if !is_total_real_poly(&exponent, var, 0) {
        return false;
    }
    let Ok(d) = diff::differentiate(&exponent, var) else {
        return false;
    };
    d.free_symbols().is_empty() && m4_support::sign_of(&d) == Some(Ordering::Less)
}

fn is_bounded_trig(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            is_total_real_poly(&args[0], var, 0)
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_bounded_trig(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_bounded_trig(b, var, depth + 1)
        }
        _ => false,
    }
}

fn is_total_real_poly(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_total_real_poly(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_total_real_poly(b, var, depth + 1)
        }
        _ => false,
    }
}

/// Certifies `c * x^p * (ln x)^k -> 0` as `x -> 0+` for `p > 0`, integer `k >= 0`.
pub(super) fn is_pow_log_zero_at_zero(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    let mut power = Rat::zero();
    let mut has_log = false;
    for item in items {
        if !item.free_symbols().contains(var) {
            if !super::rat_interval::is_finite_real_const(item, 0) {
                return false;
            }
            continue;
        }
        match item {
            Expr::Symbol(s) if s == var => {
                let Ok(next) = power.checked_add(&Rat::one()) else {
                    return false;
                };
                power = next;
            }
            Expr::Func(FuncKind::Sqrt, args)
                if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
            {
                let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2)) else {
                    return false;
                };
                let Ok(next) = power.checked_add(&half) else {
                    return false;
                };
                power = next;
            }
            Expr::Pow(base, exp) if base.as_ref() == &Expr::Symbol(var.clone()) => {
                let Some(r) = exact_eval::constant_rational(exp) else {
                    return false;
                };
                let Ok(next) = power.checked_add(&r) else {
                    return false;
                };
                power = next;
            }
            Expr::Func(FuncKind::Ln, args)
                if args.len() == 1 && args[0] == Expr::Symbol(var.clone()) =>
            {
                has_log = true;
            }
            Expr::Pow(base, exp)
                if matches!(
                    base.as_ref(),
                    Expr::Func(FuncKind::Ln, args)
                        if args.len() == 1 && args[0] == Expr::Symbol(var.clone())
                ) && exact_eval::constant_rational(exp)
                    .is_some_and(|r| r.is_integer() && r.is_positive()) =>
            {
                has_log = true;
            }
            _ => return false,
        }
    }
    has_log && power.is_positive()
}

/// Computes directional endpoint descriptors respecting `lower < upper` vs `lower > upper`.
/// Uses exact ordering first (mandatory for `Confidence::Proved`), with `f64` fallback only
/// when `exact_only` is false.
pub(super) fn endpoint_descriptors(parts: &IntegralParts) -> Option<[(Expr, LimitDir); 2]> {
    endpoint_descriptors_mode(parts, false)
}

pub(super) fn exact_endpoint_descriptors(parts: &IntegralParts) -> Option<[(Expr, LimitDir); 2]> {
    endpoint_descriptors_mode(parts, true)
}

fn endpoint_descriptors_mode(
    parts: &IntegralParts,
    exact_only: bool,
) -> Option<[(Expr, LimitDir); 2]> {
    let ord = exact_bound_order(&parts.lower, &parts.upper)
        .or_else(|| (!exact_only).then(|| approx_bound_order(&parts.lower, &parts.upper))?)?;
    let (fin_lo, fin_hi) = match ord {
        Ordering::Less => (LimitDir::Right, LimitDir::Left),
        Ordering::Greater => (LimitDir::Left, LimitDir::Right),
        Ordering::Equal => return None,
    };
    let lower = if parts.lower.is_neg_infinity() || parts.lower.is_pos_infinity() {
        LimitDir::Both
    } else {
        fin_lo
    };
    let upper = if parts.upper.is_pos_infinity() || parts.upper.is_neg_infinity() {
        LimitDir::Both
    } else {
        fin_hi
    };
    Some([(parts.lower.clone(), lower), (parts.upper.clone(), upper)])
}

/// Exact comparison of two integration endpoints (handles `±inf`, `m4_support::sign_of`, and
/// certified `rat_interval` without floating point).
pub(super) fn exact_bound_order(a: &Expr, b: &Expr) -> Option<Ordering> {
    let finite_ok =
        |e: &Expr| e.free_symbols().is_empty() && numeric_eval::numeric_value(e).is_some();
    if a.is_neg_infinity() {
        return (b.is_neg_infinity() || b.is_pos_infinity() || finite_ok(b)).then_some(
            if b.is_neg_infinity() {
                Ordering::Equal
            } else {
                Ordering::Less
            },
        );
    }
    if a.is_pos_infinity() {
        return (b.is_neg_infinity() || b.is_pos_infinity() || finite_ok(b)).then_some(
            if b.is_pos_infinity() {
                Ordering::Equal
            } else {
                Ordering::Greater
            },
        );
    }
    if b.is_neg_infinity() {
        return finite_ok(a).then_some(Ordering::Greater);
    }
    if b.is_pos_infinity() {
        return finite_ok(a).then_some(Ordering::Less);
    }
    if !(a.free_symbols().is_empty() && b.free_symbols().is_empty()) {
        return None;
    }
    let diff = Expr::add(vec![a.clone(), Expr::mul(vec![Expr::int(-1), b.clone()])]);
    if let Some(sign) = m4_support::sign_of(&diff) {
        return Some(sign);
    }
    if super::rat_interval::is_interval_positive(&diff) {
        return Some(Ordering::Greater);
    }
    if super::rat_interval::is_interval_negative(&diff) {
        return Some(Ordering::Less);
    }
    None
}

fn approx_bound_order(a: &Expr, b: &Expr) -> Option<Ordering> {
    let va = numeric_eval::numeric_value(a)?;
    let vb = numeric_eval::numeric_value(b)?;
    Some(va.total_cmp(&vb))
}

/// True when `expr` contains `Sign` (jump-discontinuous).
pub(super) fn contains_sign(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    matches!(expr, Expr::Func(FuncKind::Sign, _)) || expr.any_child(|c| contains_sign(c, depth + 1))
}

/// True when `expr` contains `Abs` or `Sign` (non-smooth/discontinuous under `diff`).
pub(super) fn contains_abs_or_sign(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    matches!(expr, Expr::Func(FuncKind::Abs | FuncKind::Sign, _))
        || expr.any_child(|c| contains_abs_or_sign(c, depth + 1))
}

/// True when `f` is continuous from the interior approach side at both endpoints.
pub(super) fn endpoints_continuous(
    f: &Expr,
    parts: &IntegralParts,
    lower_dir: LimitDir,
    upper_dir: LimitDir,
) -> bool {
    is_continuous_from_dir(f, &parts.var, &parts.lower, lower_dir, 0)
        && is_continuous_from_dir(f, &parts.var, &parts.upper, upper_dir, 0)
}

/// True only when `expr` is real-defined and continuous at finite `point` from side `dir`.
pub(super) fn is_continuous_from_dir(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> bool {
    if depth > 24 {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items
            .iter()
            .all(|i| is_continuous_from_dir(i, var, point, dir, next)),
        Expr::Pow(base, exp) => {
            is_continuous_from_dir(base, var, point, dir, next)
                && is_continuous_from_dir(exp, var, point, dir, next)
                && pow_continuous_from_dir(base, exp, var, point, dir)
        }
        Expr::Func(kind, args) => {
            args.iter()
                .all(|a| is_continuous_from_dir(a, var, point, dir, next))
                && func_continuous_from_dir(*kind, args, var, point, dir)
        }
        _ => false,
    }
}

fn pow_continuous_from_dir(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> bool {
    let sub_b = domain_check::substitute_expr(base, var, point);
    let Some(r) = exact_eval::constant_rational(exp) else {
        return is_pos_const(&sub_b);
    };
    let even_den = r
        .denom()
        .checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero());
    if r.is_zero() {
        return is_nonzero_const(&sub_b);
    }
    if !even_den {
        return r.is_positive() || is_nonzero_const(&sub_b);
    }
    if is_pos_const(&sub_b) {
        return true;
    }
    r.is_positive() && is_zero_const(&sub_b) && approaches_positive(base, var, point, dir)
}

fn func_continuous_from_dir(
    kind: FuncKind,
    args: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> bool {
    match (kind, args) {
        (
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Asinh
            | FuncKind::Erf
            | FuncKind::Si
            | FuncKind::FresnelS
            | FuncKind::FresnelC
            | FuncKind::Abs,
            [_],
        ) => true,
        (FuncKind::Tan | FuncKind::Sec | FuncKind::Cot | FuncKind::Csc, [arg]) => {
            let sub = domain_check::substitute_expr(arg, var, point);
            trig_const_avoids_pole(kind, &sub)
        }
        (FuncKind::Coth | FuncKind::Csch | FuncKind::Sign, [arg]) => {
            is_nonzero_const(&domain_check::substitute_expr(arg, var, point))
        }
        (FuncKind::Ln | FuncKind::Log | FuncKind::Log10, [arg]) => {
            is_pos_const(&domain_check::substitute_expr(arg, var, point))
        }
        (FuncKind::Sqrt, [arg]) => nonneg_from_dir(arg, var, point, dir),
        (FuncKind::Root, [deg_expr, arg]) => exact_eval::as_int(deg_expr)
            .and_then(|v| v.to_i64())
            .filter(|&d| d >= 2)
            .is_some_and(|deg| deg % 2 == 1 || nonneg_from_dir(arg, var, point, dir)),
        (
            FuncKind::Asin | FuncKind::Acos | FuncKind::Acosh | FuncKind::Atanh | FuncKind::Acoth,
            [arg],
        ) => inv_domain_continuous_from_dir(kind, arg, var, point, dir),
        _ => false,
    }
}

fn inv_domain_continuous_from_dir(
    kind: FuncKind,
    arg: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> bool {
    let neg_arg = Expr::mul(vec![Expr::int(-1), arg.clone()]);
    match kind {
        FuncKind::Asin | FuncKind::Acos => {
            let hi = Expr::add(vec![Expr::int(1), neg_arg]);
            let lo = Expr::add(vec![Expr::int(1), arg.clone()]);
            nonneg_from_dir(&hi, var, point, dir) && nonneg_from_dir(&lo, var, point, dir)
        }
        FuncKind::Acosh => nonneg_from_dir(
            &Expr::add(vec![arg.clone(), Expr::int(-1)]),
            var,
            point,
            dir,
        ),
        FuncKind::Atanh => {
            let lo = domain_check::substitute_expr(
                &Expr::add(vec![arg.clone(), Expr::int(1)]),
                var,
                point,
            );
            let hi =
                domain_check::substitute_expr(&Expr::add(vec![Expr::int(1), neg_arg]), var, point);
            is_pos_const(&lo) && is_pos_const(&hi)
        }
        FuncKind::Acoth => {
            let sub = domain_check::substitute_expr(arg, var, point);
            is_pos_const(&Expr::add(vec![sub.clone(), Expr::int(-1)]))
                || is_pos_const(&Expr::add(vec![
                    Expr::int(-1),
                    Expr::mul(vec![Expr::int(-1), sub]),
                ]))
        }
        _ => false,
    }
}

fn nonneg_from_dir(arg: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> bool {
    let sub = domain_check::substitute_expr(arg, var, point);
    is_pos_const(&sub) || (is_zero_const(&sub) && approaches_positive(arg, var, point, dir))
}

fn is_pos_const(expr: &Expr) -> bool {
    m4_support::sign_of(expr) == Some(Ordering::Greater)
        || super::rat_interval::is_interval_positive(expr)
}

fn is_nonzero_const(expr: &Expr) -> bool {
    matches!(
        m4_support::sign_of(expr),
        Some(Ordering::Greater | Ordering::Less)
    ) || super::rat_interval::is_interval_nonzero(expr)
}

fn is_zero_const(expr: &Expr) -> bool {
    eval::constant_value(expr).is_some_and(|v| v.is_zero())
        || m4_support::sign_of(expr) == Some(Ordering::Equal)
}

pub(super) fn trig_const_avoids_pole(kind: FuncKind, arg: &Expr) -> bool {
    if !arg.free_symbols().is_empty() {
        return false;
    }
    if let Some(mult) = trig_equiv_angles::pi_multiple(arg) {
        return if matches!(kind, FuncKind::Tan | FuncKind::Sec) {
            mult.denom() != Int::from_i64(2)
        } else {
            !mult.is_integer()
        };
    }
    let Some((lo, hi)) = super::rat_interval::rat_interval(arg, 0) else {
        return false;
    };
    let Ok(pi_lo) = Rat::new(Int::from_i64(3_141_592_653), Int::from_i64(1_000_000_000)) else {
        return false;
    };
    let Ok(pi_hi) = Rat::new(Int::from_i64(3_141_592_654), Int::from_i64(1_000_000_000)) else {
        return false;
    };
    let shift = if matches!(kind, FuncKind::Tan | FuncKind::Sec) {
        let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2)) else {
            return false;
        };
        half
    } else {
        Rat::zero()
    };
    // Exact certified pole-free check: `arg / pi - shift` must stay strictly inside `(k, k + 1)`.
    let div_pi = |x: &Rat, upper: bool| -> Option<Rat> {
        let den = if x.is_negative() != upper {
            &pi_lo
        } else {
            &pi_hi
        };
        x.checked_div(den).ok()?.checked_sub(&shift).ok()
    };
    let (Some(q_lo), Some(q_hi)) = (div_pi(&lo, false), div_pi(&hi, true)) else {
        return false;
    };
    let (Ok(k_lo), Ok(k_hi)) = (
        q_lo.numer().checked_div_euclid(&q_lo.denom()),
        q_hi.numer().checked_div_euclid(&q_hi.denom()),
    ) else {
        return false;
    };
    let Ok(k_next) = k_lo.checked_add(&Int::one()) else {
        return false;
    };
    k_lo == k_hi && q_lo > Rat::from_int(k_lo) && q_hi < Rat::from_int(k_next)
}
