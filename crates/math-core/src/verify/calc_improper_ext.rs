//! Independent exact TCB endpoint limits for `atan`, `abs`, and cancelling
//! polynomial-logarithm sums at `±∞`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, LimitDir, MathConst, SymbolId};
use crate::num::Rat;

use super::calc_improper_verify::{SymEnd, sym_endpoint};
use super::numeric_eval::rat_expr;
use super::{eval, exact_eval, rational_eval};

/// Exact TCB endpoint limit for `atan(arg)` using `atan(±∞) = ±π/2`.
pub(super) fn atan_endpoint(
    arg: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    match sym_endpoint(arg, var, point, dir, depth)? {
        SymEnd::PosInf => Some(SymEnd::Finite(half_pi)),
        SymEnd::NegInf => Some(SymEnd::Finite(Expr::mul(vec![Expr::int(-1), half_pi]))),
        SymEnd::Finite(v) => Some(SymEnd::Finite(Expr::func(FuncKind::Atan, vec![v]))),
    }
}

/// Exact TCB endpoint limit for `abs(arg)`.
pub(super) fn abs_endpoint(
    arg: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    match sym_endpoint(arg, var, point, dir, depth)? {
        SymEnd::PosInf | SymEnd::NegInf => Some(SymEnd::PosInf),
        SymEnd::Finite(v) => Some(SymEnd::Finite(Expr::func(FuncKind::Abs, vec![v]))),
    }
}

/// Independent TCB check for sums at `±∞` whose `c_i * ln(|P_i(x)|)` terms have
/// exact zero weighted degree `sum c_i * deg(P_i) == 0`.
pub(super) fn cancelling_log_sum_at_inf(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    depth: usize,
) -> Option<SymEnd> {
    if !point.is_pos_infinity() && !point.is_neg_infinity() {
        return None;
    }
    let mut log_count = 0usize;
    let mut degree_sum = Rat::zero();
    let mut finite = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if let Some((coeff, deg, mag_expr, is_one)) = parse_log_poly_term(item, var, point) {
            log_count += 1;
            let deg_rat = Rat::from_i64(i64::from(deg));
            degree_sum = degree_sum
                .checked_add(&coeff.checked_mul(&deg_rat).ok()?)
                .ok()?;
            if !is_one {
                finite.push(Expr::mul(vec![rat_expr(&coeff), Expr::ln(mag_expr)]));
            }
        } else {
            rest.push(item);
        }
    }
    if log_count < 2 || !degree_sum.is_zero() {
        return None;
    }
    let (mut pos, mut neg) = (false, false);
    for item in rest {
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
        (false, false) => Some(SymEnd::Finite(if finite.is_empty() {
            Expr::int(0)
        } else {
            Expr::add(finite)
        })),
    }
}

fn extract_coeff_and_log(item: &Expr) -> Option<(Rat, &Expr, bool)> {
    let mut coeff = Rat::one();
    let mut log_arg: Option<(&Expr, bool)> = None;
    let factors = match item {
        Expr::Mul(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    for f in factors {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if log_arg.is_none()
            && let Expr::Func(FuncKind::Ln, args) = f
        {
            match args.as_slice() {
                [Expr::Func(FuncKind::Abs, inner)] if inner.len() == 1 => {
                    log_arg = Some((&inner[0], true));
                }
                [inner] => log_arg = Some((inner, false)),
                _ => return None,
            }
        } else {
            return None;
        }
    }
    let (arg, has_abs) = log_arg?;
    Some((coeff, arg, has_abs))
}

fn parse_log_poly_term(
    item: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Option<(Rat, u32, Expr, bool)> {
    let (coeff, arg, has_abs) = extract_coeff_and_log(item)?;
    let (num, den) = rational_eval::fraction(arg)?;
    let den_poly = rational_eval::univariate(&den, var)?;
    if den_poly.keys().next_back().copied().unwrap_or(0) != 0 {
        return None;
    }
    let den_c = den_poly.get(&0)?;
    if den_c.is_zero() {
        return None;
    }
    let poly = rational_eval::univariate(&num, var)?;
    let deg = *poly.keys().next_back()?;
    if deg == 0 {
        return None;
    }
    let lead = poly.get(&deg)?.checked_div(den_c).ok()?;
    let sign = lead.sign_real().ok()?;
    if sign == core::cmp::Ordering::Equal {
        return None;
    }
    let is_pos = sign == core::cmp::Ordering::Greater;
    if !has_abs {
        let neg_odd = point.is_neg_infinity() && deg % 2 == 1;
        if !(is_pos ^ neg_odd) {
            return None;
        }
    }
    let mag = if is_pos {
        lead
    } else {
        crate::canon::surd::QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&lead)
            .ok()?
    };
    let one = crate::canon::surd::QuadSurd::from_rat(&Rat::one());
    let is_one = mag.cmp_real(&one).ok() == Some(core::cmp::Ordering::Equal);
    let _ = eval::constant_value(&mag.to_expr());
    Some((coeff, deg, mag.to_expr(), is_one))
}
