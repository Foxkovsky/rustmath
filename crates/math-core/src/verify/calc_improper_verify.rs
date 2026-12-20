//! Independent exact symbolic endpoint-limit and interior-singularity-split
//! verification for improper definite integrals.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Domain, Expr, FuncKind, LimitDir, Step, SymbolId};
use crate::num::Int;

use super::calc_improper_asym::{is_damped_exp_trig_zero, is_pow_log_zero_at_zero};
use super::calc_support::{IntegralClaim, IntegralParts};
use super::numeric_interval::{self as numeric, LimitOutcome, combine_ftc_divergence};
use super::{calc_deriv_equiv, diff, domain_check, eval, exact_eval, m4_support, trig_equiv};

const MAX_DEPTH: usize = 24;

#[derive(Clone, Debug)]
pub(super) enum SymEnd {
    Finite(Expr),
    PosInf,
    NegInf,
}

/// Attempts exact symbolic verification of an improper integral `F(b-) - F(a+)`.
pub(super) fn symbolic_improper(
    f: &Expr,
    parts: &IntegralParts,
    claim: &IntegralClaim,
    lower_dir: LimitDir,
    upper_dir: LimitDir,
) -> Option<Confidence> {
    let hi = sym_endpoint(f, &parts.var, &parts.upper, upper_dir, 0)?;
    let lo = sym_endpoint(f, &parts.var, &parts.lower, lower_dir, 0)?;
    match (claim, hi, lo) {
        (IntegralClaim::Value(claimed), SymEnd::Finite(h), SymEnd::Finite(l)) => {
            if !(eval_defined_finite(&h) && eval_defined_finite(&l)) {
                return None;
            }
            let diff_expr = Expr::add(vec![h, Expr::mul(vec![Expr::int(-1), l])]);
            let real = Domain::real();
            let ok = trig_equiv::equivalent(&diff_expr, claimed)
                || calc_deriv_equiv::equivalent_in_domain(&diff_expr, claimed, &real);
            ok.then_some(Confidence::Proved)
        }
        (IntegralClaim::Diverges(kind), h, l) => {
            let to_out = |e: SymEnd| match e {
                SymEnd::Finite(v) => eval_defined_finite(&v).then_some(LimitOutcome::Finite(0.0)),
                SymEnd::PosInf => Some(LimitOutcome::PosInfinity),
                SymEnd::NegInf => Some(LimitOutcome::NegInfinity),
            };
            let (ho, lo) = (to_out(h)?, to_out(l)?);
            (combine_ftc_divergence(ho, lo) == Some(*kind)).then_some(Confidence::Proved)
        }
        _ => None,
    }
}

/// Verifies an interior-singularity split `∫_a^b f = ∫_a^c f + ∫_c^b f` when `step.args`
/// witnesses `[primitive, split_point]` and both sub-intervals are discontinuity-free
/// with convergent exact improper endpoint limits.
pub(super) fn verify_interior_split(
    parts: &IntegralParts,
    claim: &IntegralClaim,
    step: &Step,
) -> Option<Confidence> {
    let IntegralClaim::Value(claimed) = claim else {
        return None;
    };
    let split_point = step.args.get(1)?;
    let dirs = split_bounds_dirs(parts, split_point)?;
    let (f, Confidence::Proved) = super::calc_verify::primitive(parts, step)? else {
        return None;
    };
    if numeric::has_interior_discontinuity_for(&f, &parts.var, &parts.lower, split_point)
        || numeric::has_interior_discontinuity_for(&f, &parts.var, split_point, &parts.upper)
    {
        return None;
    }
    let (SymEnd::Finite(a), SymEnd::Finite(cl), SymEnd::Finite(cr), SymEnd::Finite(b)) = (
        sym_endpoint(&f, &parts.var, &parts.lower, dirs.0, 0)?,
        sym_endpoint(&f, &parts.var, split_point, dirs.1, 0)?,
        sym_endpoint(&f, &parts.var, split_point, dirs.2, 0)?,
        sym_endpoint(&f, &parts.var, &parts.upper, dirs.3, 0)?,
    ) else {
        return None;
    };
    if !(eval_defined_finite(&a)
        && eval_defined_finite(&cl)
        && eval_defined_finite(&cr)
        && eval_defined_finite(&b))
    {
        return None;
    }
    let total = Expr::add(vec![
        cl,
        Expr::mul(vec![Expr::int(-1), a]),
        b,
        Expr::mul(vec![Expr::int(-1), cr]),
    ]);
    let real = Domain::real();
    (trig_equiv::equivalent(&total, claimed)
        || calc_deriv_equiv::equivalent_in_domain(&total, claimed, &real))
    .then_some(Confidence::Proved)
}

fn split_bounds_dirs(
    parts: &IntegralParts,
    split_point: &Expr,
) -> Option<(LimitDir, LimitDir, LimitDir, LimitDir)> {
    let ord = super::calc_improper_asym::exact_bound_order(&parts.lower, &parts.upper)?;
    let (lo_expr, hi_expr, dirs) = match ord {
        Ordering::Less => (
            &parts.lower,
            &parts.upper,
            (
                LimitDir::Right,
                LimitDir::Left,
                LimitDir::Right,
                LimitDir::Left,
            ),
        ),
        Ordering::Greater => (
            &parts.upper,
            &parts.lower,
            (
                LimitDir::Left,
                LimitDir::Right,
                LimitDir::Left,
                LimitDir::Right,
            ),
        ),
        Ordering::Equal => return None,
    };
    if super::calc_improper_asym::exact_bound_order(lo_expr, split_point) != Some(Ordering::Less)
        || super::calc_improper_asym::exact_bound_order(split_point, hi_expr)
            != Some(Ordering::Less)
        || numeric::has_interior_discontinuity_for(
            &parts.body,
            &parts.var,
            &parts.lower,
            split_point,
        )
        || numeric::has_interior_discontinuity_for(
            &parts.body,
            &parts.var,
            split_point,
            &parts.upper,
        )
    {
        return None;
    }
    Some(dirs)
}

pub(super) fn sym_endpoint(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    if depth > MAX_DEPTH {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return Some(SymEnd::Finite(expr.clone()));
    }
    if !point.is_pos_infinity()
        && !point.is_neg_infinity()
        && super::calc_improper_asym::is_continuous_from_dir(expr, var, point, dir, 0)
    {
        let sub = domain_check::substitute_expr(expr, var, point);
        if eval_defined_finite(&sub) {
            return Some(SymEnd::Finite(sub));
        }
    }
    if point.is_pos_infinity() && is_damped_exp_trig_zero(expr, var) {
        return Some(SymEnd::Finite(Expr::int(0)));
    }
    if is_zero_point(point) && dir == LimitDir::Right && is_pow_log_zero_at_zero(expr, var) {
        return Some(SymEnd::Finite(Expr::int(0)));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some(if point.is_pos_infinity() {
            SymEnd::PosInf
        } else if point.is_neg_infinity() {
            SymEnd::NegInf
        } else {
            SymEnd::Finite(point.clone())
        }),
        Expr::Add(items) => add_endpoints(items, var, point, dir, depth + 1),
        Expr::Mul(items) => mul_endpoints(items, var, point, dir, depth + 1),
        Expr::Pow(base, exp) => pow_endpoint(base, exp, var, point, dir, depth + 1),
        Expr::Func(kind, args) => func_endpoint(*kind, args, var, point, dir, depth + 1),
        _ => None,
    }
}

fn func_endpoint(
    kind: FuncKind,
    args: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    match (kind, args) {
        (FuncKind::Ln, [arg]) => match sym_endpoint(arg, var, point, dir, depth)? {
            SymEnd::PosInf => Some(SymEnd::PosInf),
            SymEnd::Finite(v) if is_zero_const(&v) => {
                approaches_positive(arg, var, point, dir).then_some(SymEnd::NegInf)
            }
            SymEnd::Finite(v) if m4_support::sign_of(&v) == Some(Ordering::Greater) => {
                Some(SymEnd::Finite(Expr::ln(v)))
            }
            _ => None,
        },
        (FuncKind::Sqrt, [arg]) => match sym_endpoint(arg, var, point, dir, depth)? {
            SymEnd::PosInf => Some(SymEnd::PosInf),
            SymEnd::Finite(v) if is_zero_const(&v) => {
                approaches_positive(arg, var, point, dir).then_some(SymEnd::Finite(Expr::int(0)))
            }
            SymEnd::Finite(v) if m4_support::sign_of(&v) == Some(Ordering::Greater) => {
                Some(SymEnd::Finite(Expr::func(FuncKind::Sqrt, vec![v])))
            }
            _ => None,
        },
        (FuncKind::Root, [deg_expr, arg]) => {
            let deg = exact_eval::as_int(deg_expr)?.to_i64().filter(|&d| d >= 2)?;
            match sym_endpoint(arg, var, point, dir, depth)? {
                SymEnd::PosInf => Some(SymEnd::PosInf),
                SymEnd::NegInf if deg % 2 == 1 => Some(SymEnd::NegInf),
                SymEnd::Finite(v) if is_zero_const(&v) => (deg % 2 == 1
                    || approaches_positive(arg, var, point, dir))
                .then_some(SymEnd::Finite(Expr::int(0))),
                SymEnd::Finite(v)
                    if deg % 2 == 1 || m4_support::sign_of(&v) == Some(Ordering::Greater) =>
                {
                    Some(SymEnd::Finite(Expr::func(
                        FuncKind::Root,
                        vec![deg_expr.clone(), v],
                    )))
                }
                _ => None,
            }
        }
        (FuncKind::Atan, [arg]) => {
            super::calc_improper_ext::atan_endpoint(arg, var, point, dir, depth)
        }
        (FuncKind::Abs, [arg]) => {
            super::calc_improper_ext::abs_endpoint(arg, var, point, dir, depth)
        }
        _ => None,
    }
}

fn add_endpoints(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    if let Some(res) =
        super::calc_improper_ext::cancelling_log_sum_at_inf(items, var, point, dir, depth)
    {
        return Some(res);
    }
    let mut finite = Vec::new();
    let (mut pos, mut neg) = (false, false);
    for item in items {
        match sym_endpoint(item, var, point, dir, depth)? {
            SymEnd::Finite(v) => finite.push(v),
            SymEnd::PosInf => pos = true,
            SymEnd::NegInf => neg = true,
        }
    }
    match (pos, neg) {
        (true, true) => None,
        (true, false) => Some(SymEnd::PosInf),
        (false, true) => Some(SymEnd::NegInf),
        (false, false) => Some(SymEnd::Finite(Expr::add(finite))),
    }
}

fn mul_endpoints(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    let mut finite = Vec::new();
    let mut inf_sign: Option<i8> = None;
    for item in items {
        match sym_endpoint(item, var, point, dir, depth)? {
            SymEnd::Finite(v) => finite.push(v),
            SymEnd::PosInf => inf_sign = Some(inf_sign.unwrap_or(1)),
            SymEnd::NegInf => inf_sign = Some(-inf_sign.unwrap_or(1)),
        }
    }
    if let Some(mut s) = inf_sign {
        for f in &finite {
            match m4_support::sign_of(f) {
                Some(Ordering::Greater) => {}
                Some(Ordering::Less) => s = -s,
                _ => return None,
            }
        }
        return Some(if s > 0 {
            SymEnd::PosInf
        } else {
            SymEnd::NegInf
        });
    }
    Some(SymEnd::Finite(Expr::mul(finite)))
}

fn pow_endpoint(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    if !base.free_symbols().contains(var) && exp.free_symbols().contains(var) {
        return const_base_pow_endpoint(base, exp, var, point, dir, depth);
    }
    let r = exact_eval::constant_rational(exp)?;
    if r.is_zero() {
        return None;
    }
    let inner = sym_endpoint(base, var, point, dir, depth)?;
    let even_num = is_even_int(&r.numer());
    let even_den = is_even_int(&r.denom());
    match inner {
        SymEnd::PosInf => Some(if r.is_negative() {
            SymEnd::Finite(Expr::int(0))
        } else {
            SymEnd::PosInf
        }),
        SymEnd::NegInf if !even_den => Some(if r.is_negative() {
            SymEnd::Finite(Expr::int(0))
        } else if even_num {
            SymEnd::PosInf
        } else {
            SymEnd::NegInf
        }),
        SymEnd::Finite(v) if is_zero_const(&v) => {
            pow_zero_endpoint(base, r.is_positive(), even_num, even_den, var, point, dir)
        }
        SymEnd::Finite(v) => {
            if even_den && m4_support::sign_of(&v) != Some(Ordering::Greater) {
                return None;
            }
            if !even_den && m4_support::sign_of(&v) == Some(Ordering::Less) {
                let neg_v = Expr::mul(vec![Expr::int(-1), v]);
                let mag = Expr::pow(neg_v, exp.clone());
                return Some(SymEnd::Finite(if even_num {
                    mag
                } else {
                    Expr::mul(vec![Expr::int(-1), mag])
                }));
            }
            Some(SymEnd::Finite(Expr::pow(v, exp.clone())))
        }
        _ => None,
    }
}

fn const_base_pow_endpoint(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    let gt_one = if matches!(
        base,
        Expr::Const(crate::ast::MathConst::E | crate::ast::MathConst::Pi)
    ) {
        true
    } else {
        let r = exact_eval::constant_rational(base)?;
        if !r.is_positive() || r.is_one() {
            return None;
        }
        r > crate::num::Rat::one()
    };
    match sym_endpoint(exp, var, point, dir, depth)? {
        SymEnd::Finite(v) => Some(SymEnd::Finite(Expr::pow(base.clone(), v))),
        SymEnd::PosInf => Some(if gt_one {
            SymEnd::PosInf
        } else {
            SymEnd::Finite(Expr::int(0))
        }),
        SymEnd::NegInf => Some(if gt_one {
            SymEnd::Finite(Expr::int(0))
        } else {
            SymEnd::PosInf
        }),
    }
}

fn pow_zero_endpoint(
    base: &Expr,
    positive: bool,
    even_num: bool,
    even_den: bool,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<SymEnd> {
    if positive {
        return (!even_den || approaches_positive(base, var, point, dir))
            .then_some(SymEnd::Finite(Expr::int(0)));
    }
    if even_num && !even_den {
        return Some(SymEnd::PosInf);
    }
    let side = match dir {
        LimitDir::Right => true,
        LimitDir::Left => false,
        LimitDir::Both => return None,
    };
    match side_sign(base, var, point, side)? {
        Ordering::Greater => Some(SymEnd::PosInf),
        Ordering::Less if !even_den => Some(SymEnd::NegInf),
        _ => None,
    }
}

pub(super) fn eval_defined_finite(expr: &Expr) -> bool {
    expr.free_symbols().is_empty()
        && domain_check::check_domain(&Domain::real(), expr, expr).is_ok()
        && (m4_support::sign_of(expr).is_some()
            || super::numeric_eval::numeric_value(expr).is_some())
}

pub(super) fn approaches_positive(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> bool {
    let right = match dir {
        LimitDir::Right => true,
        LimitDir::Left => false,
        LimitDir::Both => return false,
    };
    side_sign(expr, var, point, right) == Some(Ordering::Greater)
}

fn side_sign(expr: &Expr, var: &SymbolId, point: &Expr, right: bool) -> Option<Ordering> {
    if super::calc_improper_asym::contains_abs_or_sign(expr, 0) {
        return None;
    }
    let mut cur = expr.clone();
    for order in 0..=4usize {
        let at = domain_check::substitute_expr(&cur, var, point);
        match m4_support::sign_of(&at)? {
            Ordering::Equal => cur = diff::differentiate(&cur, var).ok()?,
            sign => {
                return Some(if !right && order % 2 == 1 {
                    sign.reverse()
                } else {
                    sign
                });
            }
        }
    }
    None
}

fn is_zero_point(point: &Expr) -> bool {
    eval::constant_value(point).is_some_and(|v| v.is_zero())
}

fn is_zero_const(expr: &Expr) -> bool {
    eval::constant_value(expr).is_some_and(|v| v.is_zero())
        || m4_support::sign_of(expr) == Some(Ordering::Equal)
}

fn is_even_int(v: &Int) -> bool {
    v.checked_rem_euclid(&Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero())
}
