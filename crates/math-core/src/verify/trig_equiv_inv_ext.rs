//! Extended exact inverse-trig angle algebra, special-angle shifts, and
//! certified inverse-trig rational intervals for the independent verifier.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::exact_eval;
use super::rat_interval::rat_interval;
use super::trig_equiv_angles::{pi_multiple, special_value};

const PI_LO_NUM: i64 = 314_159;
const PI_HI_NUM: i64 = 314_160;
const PI_DEN: i64 = 100_000;

/// Evaluates `outer(r * inner(u))` for `inner in {asin, acos, atan, acot}`
/// and `r in {+-1, +-2, +-3, +-1/2, +-1/4}` using exact algebraic identities.
pub(super) fn exact_scaled_inv(outer: FuncKind, argument: &Expr) -> Option<Expr> {
    if !matches!(
        outer,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    ) {
        return None;
    }
    let (coeff, inner, arg) = split_scaled_inv(argument)?;
    let (mut s, mut c, half_sin_sign) = base_sin_cos(inner, arg)?;
    let neg = coeff.is_negative();
    let mag = coeff.abs();
    let (num, den) = (mag.numer().to_i64()?, mag.denom().to_i64()?);
    match (num, den) {
        (1, 1) => {}
        (2, 1) => (s, c) = double_sin_cos(&s, &c),
        (3, 1) => (s, c) = triple_sin_cos(&s, &c),
        (1, 2) => (s, c) = halve_sin_cos(&c, half_sin_sign),
        (1, 4) => {
            let (_, c1) = halve_sin_cos(&c, half_sin_sign);
            (s, c) = halve_sin_cos(&c1, half_sin_sign);
        }
        _ => return None,
    }
    if neg {
        s = norm_surd(neg_expr(s));
    }
    project_trig(outer, s, c)
}

fn split_scaled_inv(expr: &Expr) -> Option<(Rat, FuncKind, &Expr)> {
    match expr {
        Expr::Func(kind, args)
            if matches!(
                kind,
                FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot
            ) && args.len() == 1 =>
        {
            Some((Rat::one(), *kind, &args[0]))
        }
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut found: Option<(FuncKind, &Expr)> = None;
            for item in items {
                if let Some(r) = exact_eval::constant_rational(item) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if found.is_none()
                    && let Expr::Func(kind, args) = item
                    && matches!(
                        kind,
                        FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot
                    )
                    && args.len() == 1
                {
                    found = Some((*kind, &args[0]));
                } else {
                    return None;
                }
            }
            let (kind, arg) = found?;
            Some((coeff, kind, arg))
        }
        _ => None,
    }
}

fn base_sin_cos(inner: FuncKind, arg: &Expr) -> Option<(Expr, Expr, i8)> {
    let val = exact_eval::constant_expr_value(arg)?;
    let u = val.to_expr();
    let one = QuadSurd::from_rat(&Rat::one());
    let u_sq = val.checked_mul(&val).ok()?;
    match inner {
        FuncKind::Asin | FuncKind::Acos => {
            let rem = one.checked_sub(&u_sq).ok()?;
            if rem.sign_real().ok()? == Ordering::Less {
                return None;
            }
            let rad = norm_surd(Expr::func(FuncKind::Sqrt, vec![rem.to_expr()]));
            if inner == FuncKind::Asin {
                let sign = match val.sign_real().ok()? {
                    Ordering::Less => -1,
                    Ordering::Equal | Ordering::Greater => 1,
                };
                Some((u, rad, sign))
            } else {
                Some((rad, u, 1))
            }
        }
        FuncKind::Atan | FuncKind::Acot => {
            let rad = norm_surd(Expr::func(
                FuncKind::Sqrt,
                vec![one.checked_add(&u_sq).ok()?.to_expr()],
            ));
            if inner == FuncKind::Atan {
                let sign = match val.sign_real().ok()? {
                    Ordering::Less => -1,
                    Ordering::Equal | Ordering::Greater => 1,
                };
                Some((
                    norm_surd(div_expr(u, rad.clone())),
                    norm_surd(div_expr(Expr::int(1), rad)),
                    sign,
                ))
            } else {
                Some((
                    norm_surd(div_expr(Expr::int(1), rad.clone())),
                    norm_surd(div_expr(u, rad)),
                    1,
                ))
            }
        }
        _ => None,
    }
}

fn double_sin_cos(s: &Expr, c: &Expr) -> (Expr, Expr) {
    let s2 = norm_surd(Expr::mul(vec![Expr::int(2), s.clone(), c.clone()]));
    let c2 = norm_surd(Expr::add(vec![
        Expr::pow(c.clone(), Expr::int(2)),
        neg_expr(Expr::pow(s.clone(), Expr::int(2))),
    ]));
    (s2, c2)
}

fn triple_sin_cos(s: &Expr, c: &Expr) -> (Expr, Expr) {
    let s3 = norm_surd(Expr::add(vec![
        Expr::mul(vec![Expr::int(3), s.clone()]),
        Expr::mul(vec![Expr::int(-4), Expr::pow(s.clone(), Expr::int(3))]),
    ]));
    let c3 = norm_surd(Expr::add(vec![
        Expr::mul(vec![Expr::int(4), Expr::pow(c.clone(), Expr::int(3))]),
        Expr::mul(vec![Expr::int(-3), c.clone()]),
    ]));
    (s3, c3)
}

fn halve_sin_cos(c: &Expr, sin_sign: i8) -> (Expr, Expr) {
    let half = Expr::rat(1, 2);
    let sin_rad = norm_surd(Expr::mul(vec![
        half.clone(),
        Expr::add(vec![Expr::int(1), neg_expr(c.clone())]),
    ]));
    let cos_rad = norm_surd(Expr::mul(vec![
        half,
        Expr::add(vec![Expr::int(1), c.clone()]),
    ]));
    let raw_s = norm_surd(Expr::func(FuncKind::Sqrt, vec![sin_rad]));
    let s = if sin_sign < 0 {
        norm_surd(neg_expr(raw_s))
    } else {
        raw_s
    };
    let c_half = norm_surd(Expr::func(FuncKind::Sqrt, vec![cos_rad]));
    (s, c_half)
}

fn project_trig(outer: FuncKind, s: Expr, c: Expr) -> Option<Expr> {
    let nonzero = |e: &Expr| -> bool {
        if let Some(v) = exact_eval::constant_expr_value(e) {
            return !v.is_zero();
        }
        rat_interval(e, 0).is_some_and(|(lo, hi)| lo.is_positive() || hi.is_negative())
    };
    match outer {
        FuncKind::Sin => Some(s),
        FuncKind::Cos => Some(c),
        FuncKind::Tan if nonzero(&c) => Some(norm_surd(div_expr(s, c))),
        FuncKind::Cot if nonzero(&s) => Some(norm_surd(div_expr(c, s))),
        FuncKind::Sec if nonzero(&c) => Some(norm_surd(div_expr(Expr::int(1), c))),
        FuncKind::Csc if nonzero(&s) => Some(norm_surd(div_expr(Expr::int(1), s))),
        _ => None,
    }
}

/// Expands `sin(u + c)` or `cos(u + c)` when `c` is a non-zero `pi/12`-grid angle.
pub(super) fn shifted_trig_expr(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return None;
    }
    let (base, sin_c, cos_c) = split_special_pi_shift(argument)?;
    let su = Expr::func(FuncKind::Sin, vec![base.clone()]);
    let cu = Expr::func(FuncKind::Cos, vec![base]);
    let is_zero = |e: &Expr| matches!(e, Expr::Int(v) if v.is_zero());
    let mut terms = Vec::new();
    if kind == FuncKind::Sin {
        if !is_zero(&cos_c) {
            terms.push(Expr::mul(vec![su, cos_c]));
        }
        if !is_zero(&sin_c) {
            terms.push(Expr::mul(vec![cu, sin_c]));
        }
    } else {
        if !is_zero(&cos_c) {
            terms.push(Expr::mul(vec![cu, cos_c]));
        }
        if !is_zero(&sin_c) {
            terms.push(Expr::mul(vec![Expr::int(-1), su, sin_c]));
        }
    }
    match terms.len() {
        0 => Some(Expr::int(0)),
        1 => Some(terms.remove(0)),
        _ => Some(Expr::add(terms)),
    }
}

/// Splits `arg = rest + r*pi` when `rest` is non-empty and `r*pi` lies on the `pi/12` grid.
pub(super) fn split_special_pi_shift(arg: &Expr) -> Option<(Expr, Expr, Expr)> {
    let Expr::Add(items) = arg else {
        return None;
    };
    let mut pi_sum = Rat::zero();
    let mut rest = Vec::new();
    for item in items {
        if let Some(r) = pi_multiple(item) {
            pi_sum = pi_sum.checked_add(&r).ok()?;
        } else {
            rest.push(item.clone());
        }
    }
    if rest.is_empty() || pi_sum.is_zero() {
        return None;
    }
    let shift = Expr::mul(vec![Expr::Rat(pi_sum), Expr::constant(MathConst::Pi)]);
    let s = special_value(FuncKind::Sin, &shift)?;
    let c = special_value(FuncKind::Cos, &shift)?;
    let base = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::add(rest)
    };
    Some((base, s, c))
}

/// Extracts a common integer multiple `k in 2..=6` from an additive polynomial angle `k * base`.
pub(super) fn extract_add_int_multiple(argument: &Expr) -> Option<(u32, Expr)> {
    let Expr::Add(_) = argument else {
        return None;
    };
    let poly = MultiPoly::from_expr(argument).ok()??;
    if poly.terms().len() < 2 {
        return None;
    }
    let mut gcd: Option<u64> = None;
    for coeff in poly.terms().values() {
        if !coeff.is_integer() {
            return None;
        }
        let val = coeff.numer().abs().to_i64()?.unsigned_abs();
        gcd = Some(match gcd {
            None => val,
            Some(prev) => u64_gcd(prev, val),
        });
    }
    let g = gcd?;
    let k = (2u64..=6).rev().find(|&d| g.is_multiple_of(d))?;
    let inv = Rat::new(Int::one(), Int::from_u64(k)).ok()?;
    let scaled = poly.checked_scale(&inv).ok()?;
    Some((u32::try_from(k).ok()?, scaled.to_expr()))
}

/// Certified rational bounds for `asin`, `acos`, `atan`, `acot` using `sin(t) <= t`.
pub(super) fn inv_trig_interval(kind: FuncKind, arg: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    let (lo, hi) = rat_interval(arg, depth)?;
    let one = Rat::one();
    let neg_one = one.neg_val();
    let pi_lo = Rat::new(Int::from_i64(PI_LO_NUM), Int::from_i64(PI_DEN)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(PI_HI_NUM), Int::from_i64(PI_DEN)).ok()?;
    let half_pi_lo = pi_lo.checked_div(&Rat::from_i64(2)).ok()?;
    let half_pi_hi = pi_hi.checked_div(&Rat::from_i64(2)).ok()?;
    match kind {
        FuncKind::Asin if lo >= neg_one && hi <= one => {
            let a = asin_lower(&lo, &half_pi_hi)?;
            let b = asin_upper(&hi, &half_pi_hi)?;
            Some((a, b))
        }
        FuncKind::Acos if lo >= neg_one && hi <= one => {
            let a = half_pi_lo
                .checked_sub(&asin_upper(&hi, &half_pi_hi)?)
                .ok()?
                .max(Rat::zero());
            let b = half_pi_hi
                .checked_sub(&asin_lower(&lo, &half_pi_hi)?)
                .ok()?;
            Some((a, b))
        }
        FuncKind::Atan => {
            let a = atan_lower(&lo, &half_pi_lo, &half_pi_hi)?;
            let b = atan_upper(&hi, &half_pi_lo, &half_pi_hi)?;
            Some((a, b))
        }
        FuncKind::Acot => {
            let a = half_pi_lo
                .checked_sub(&atan_upper(&hi, &half_pi_lo, &half_pi_hi)?)
                .ok()?
                .max(Rat::zero());
            let b = half_pi_hi
                .checked_sub(&atan_lower(&lo, &half_pi_lo, &half_pi_hi)?)
                .ok()?;
            Some((a, b))
        }
        _ => None,
    }
}

/// Strict sign-certifying bounds for `sin`/`cos` of an arbitrary constant angle via `rat_interval`.
pub(super) fn general_circular_bounds(
    kind: FuncKind,
    angle: &Expr,
    depth: usize,
) -> Option<(Rat, Rat)> {
    if !matches!(kind, FuncKind::Sin | FuncKind::Cos) {
        return None;
    }
    let (lo, hi) = rat_interval(angle, depth)?;
    let pi_lo = Rat::new(Int::from_i64(PI_LO_NUM), Int::from_i64(PI_DEN)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(PI_HI_NUM), Int::from_i64(PI_DEN)).ok()?;
    let (mut a, mut b) = (lo, hi);
    if kind == FuncKind::Cos {
        let half_lo = pi_lo.checked_div(&Rat::from_i64(2)).ok()?;
        let half_hi = pi_hi.checked_div(&Rat::from_i64(2)).ok()?;
        a = a.checked_add(&half_lo).ok()?;
        b = b.checked_add(&half_hi).ok()?;
    }
    let u_lo = div_pi_min(&a, &pi_lo, &pi_hi)?;
    let u_hi = div_pi_max(&b, &pi_lo, &pi_hi)?;
    let k_lo = floor_rat(&u_lo)?;
    let k_hi = floor_rat(&u_hi)?;
    let k_lo_rat = Rat::from_i64(k_lo);
    let k_hi_rat = Rat::from_i64(k_lo + 1);
    if k_lo != k_hi || u_lo <= k_lo_rat || u_hi >= k_hi_rat {
        return None;
    }
    // Concavity of sin(pi*x) on [0, 1]: sin(pi*x) >= 2 * min(x, 1 - x) > min(x, 1 - x).
    let d_lo = u_lo.checked_sub(&k_lo_rat).ok()?;
    let d_hi = k_hi_rat.checked_sub(&u_hi).ok()?;
    let bound = d_lo.min(d_hi).min(Rat::one());
    Some(if k_lo.rem_euclid(2) == 0 {
        (bound, Rat::one())
    } else {
        (Rat::from_i64(-1), bound.neg_val())
    })
}

fn asin_lower(x: &Rat, half_pi_hi: &Rat) -> Option<Rat> {
    if !x.is_negative() {
        return Some(x.clone());
    }
    let margin = Rat::one().checked_sub(&x.checked_pow(2).ok()?).ok()?;
    margin.checked_sub(half_pi_hi).ok()
}

fn asin_upper(x: &Rat, half_pi_hi: &Rat) -> Option<Rat> {
    if !x.is_positive() {
        return Some(x.clone());
    }
    let margin = Rat::one().checked_sub(&x.checked_pow(2).ok()?).ok()?;
    half_pi_hi.checked_sub(&margin).ok()
}

fn atan_unit_bounds(x: &Rat) -> Option<(Rat, Rat)> {
    let x2 = x.checked_pow(2).ok()?;
    let x3 = x2.checked_mul(x).ok()?;
    let x5 = x3.checked_mul(&x2).ok()?;
    let lo = x
        .checked_sub(&x3.checked_div(&Rat::from_i64(3)).ok()?)
        .ok()?;
    let hi = lo
        .checked_add(&x5.checked_div(&Rat::from_i64(5)).ok()?)
        .ok()?;
    Some((lo, hi))
}

fn atan_pos_bounds(x: &Rat, half_pi_lo: &Rat, half_pi_hi: &Rat) -> Option<(Rat, Rat)> {
    if x.is_zero() {
        return Some((Rat::zero(), Rat::zero()));
    }
    if *x <= Rat::one() {
        return atan_unit_bounds(x);
    }
    let inv = Rat::one().checked_div(x).ok()?;
    let (inv_lo, inv_hi) = atan_unit_bounds(&inv)?;
    Some((
        half_pi_lo.checked_sub(&inv_hi).ok()?,
        half_pi_hi.checked_sub(&inv_lo).ok()?,
    ))
}

fn atan_lower(x: &Rat, half_pi_lo: &Rat, half_pi_hi: &Rat) -> Option<Rat> {
    if x.is_negative() {
        Some(
            atan_pos_bounds(&x.neg_val(), half_pi_lo, half_pi_hi)?
                .1
                .neg_val(),
        )
    } else {
        Some(atan_pos_bounds(x, half_pi_lo, half_pi_hi)?.0)
    }
}

fn atan_upper(x: &Rat, half_pi_lo: &Rat, half_pi_hi: &Rat) -> Option<Rat> {
    if x.is_negative() {
        Some(
            atan_pos_bounds(&x.neg_val(), half_pi_lo, half_pi_hi)?
                .0
                .neg_val(),
        )
    } else {
        Some(atan_pos_bounds(x, half_pi_lo, half_pi_hi)?.1)
    }
}

fn div_pi_min(x: &Rat, pi_lo: &Rat, pi_hi: &Rat) -> Option<Rat> {
    let (a, b) = (x.checked_div(pi_lo).ok()?, x.checked_div(pi_hi).ok()?);
    Some(a.min(b))
}

fn div_pi_max(x: &Rat, pi_lo: &Rat, pi_hi: &Rat) -> Option<Rat> {
    let (a, b) = (x.checked_div(pi_lo).ok()?, x.checked_div(pi_hi).ok()?);
    Some(a.max(b))
}

fn floor_rat(r: &Rat) -> Option<i64> {
    let (n, d) = (r.numer().to_i64()?, r.denom().to_i64()?);
    (d > 0).then(|| n.div_euclid(d))
}

fn u64_gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn norm_surd(value: Expr) -> Expr {
    exact_eval::constant_expr_value(&value)
        .map(|s| s.to_expr())
        .unwrap_or(value)
}

fn neg_expr(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}

fn div_expr(num: Expr, den: Expr) -> Expr {
    Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
}

/// Certified alternating Taylor bound for `cos(t)` on `[0, pi/4]`.
pub(super) fn cos_taylor_bound(t: &Rat, include_sixth: bool) -> Option<Rat> {
    let t2 = t.checked_pow(2).ok()?;
    let t4 = t2.checked_pow(2).ok()?;
    let mut val = Rat::one()
        .checked_sub(&t2.checked_div(&Rat::from_i64(2)).ok()?)
        .ok()?
        .checked_add(&t4.checked_div(&Rat::from_i64(24)).ok()?)
        .ok()?;
    if include_sixth {
        let t6 = t4.checked_mul(&t2).ok()?;
        val = val
            .checked_sub(&t6.checked_div(&Rat::from_i64(720)).ok()?)
            .ok()?;
    }
    Some(val)
}
