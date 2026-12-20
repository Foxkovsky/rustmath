//! Certified exact rational interval arithmetic for constant expressions.
//!
//! Uses only exact `Rat` bounds (`e`, `pi`, `sqrt`, `ln`/`log`, integer/real powers)
//! so every positivity/negativity/non-zero claim is sound without floating point.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::num::{Int, Rat};

use super::exact_eval;

/// Proves `expr > 0` via certified exact `Rat` interval arithmetic.
pub(crate) fn is_interval_positive(expr: &Expr) -> bool {
    expr.free_symbols().is_empty() && rat_interval(expr, 0).is_some_and(|(lo, _)| lo.is_positive())
}

/// Proves `expr < 0` via certified exact `Rat` interval arithmetic.
pub(crate) fn is_interval_negative(expr: &Expr) -> bool {
    expr.free_symbols().is_empty() && rat_interval(expr, 0).is_some_and(|(_, hi)| hi.is_negative())
}

/// Proves `expr != 0` via certified exact `Rat` interval arithmetic.
pub(crate) fn is_interval_nonzero(expr: &Expr) -> bool {
    is_interval_positive(expr) || is_interval_negative(expr)
}

/// Conservatively certifies that a constant expression denotes a finite real number.
pub(crate) fn is_finite_real_const(expr: &Expr, depth: usize) -> bool {
    if depth > 16 || expr.node_count() > 24 || !expr.free_symbols().is_empty() {
        return false;
    }
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::E | MathConst::Pi) => true,
        Expr::Const(MathConst::I | MathConst::Infinity) => false,
        Expr::Add(items) | Expr::Mul(items) => items
            .iter()
            .all(|item| is_finite_real_const(item, depth + 1)),
        Expr::Pow(base, exp) => {
            if matches!(base.as_ref(), Expr::Const(MathConst::E | MathConst::Pi))
                || exact_eval::as_rat(base).is_some_and(|r| r.is_positive())
            {
                return is_finite_real_const(exp, depth + 1);
            }
            if matches!(exp.as_ref(), Expr::Int(v) if v.is_positive()) {
                return is_finite_real_const(base, depth + 1);
            }
            rat_interval(expr, 0).is_some()
                || crate::canon::surd::QuadSurd::try_from_expr(expr)
                    .ok()
                    .flatten()
                    .is_some()
        }
        Expr::Func(FuncKind::Root, args)
            if args.len() == 2
                && exact_eval::as_int(&args[0])
                    .and_then(Int::to_i64)
                    .is_some_and(|d| d >= 3 && d % 2 != 0) =>
        {
            is_finite_real_const(&args[1], depth + 1)
        }
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Abs,
            args,
        ) if args.len() == 1 => is_finite_real_const(&args[0], depth + 1),
        _ => {
            rat_interval(expr, 0).is_some()
                || crate::canon::surd::QuadSurd::try_from_expr(expr)
                    .ok()
                    .flatten()
                    .is_some()
        }
    }
}

/// Conservatively certifies that every constant subexpression inside `expr` is finite real.
pub(crate) fn all_const_subterms_finite(expr: &Expr, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    if expr.free_symbols().is_empty() {
        return is_finite_real_const(expr, 0);
    }
    match expr {
        Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => items
            .iter()
            .all(|child| all_const_subterms_finite(child, depth + 1)),
        Expr::Pow(base, exp) => {
            all_const_subterms_finite(base, depth + 1) && all_const_subterms_finite(exp, depth + 1)
        }
        _ => false,
    }
}

/// Computes certified `[lo, hi]` with `lo <= expr <= hi`, or `None`.
pub(crate) fn rat_interval(expr: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    if depth > 32 {
        return None;
    }
    match expr {
        Expr::Int(v) => {
            let r = Rat::from_int(v.clone());
            Some((r.clone(), r))
        }
        Expr::Rat(r) => Some((r.clone(), r.clone())),
        Expr::Const(MathConst::E) => Some((
            Rat::new(Int::from_i64(2_718_281_828), Int::from_i64(1_000_000_000)).ok()?,
            Rat::new(Int::from_i64(2_718_281_829), Int::from_i64(1_000_000_000)).ok()?,
        )),
        Expr::Const(MathConst::Pi) => Some((
            Rat::new(Int::from_i64(3_141_592_653), Int::from_i64(1_000_000_000)).ok()?,
            Rat::new(Int::from_i64(3_141_592_654), Int::from_i64(1_000_000_000)).ok()?,
        )),
        Expr::Add(items) => interval_add(items, depth + 1),
        Expr::Mul(items) => interval_mul(items, depth + 1),
        Expr::Pow(base, exp) => interval_pow_expr(base, exp, depth + 1),
        Expr::Func(kind, args) => interval_func(*kind, args, depth + 1),
        _ => None,
    }
}

fn interval_add(items: &[Expr], depth: usize) -> Option<(Rat, Rat)> {
    let (mut lo, mut hi) = (Rat::zero(), Rat::zero());
    for item in items {
        let (a, b) = rat_interval(item, depth)?;
        lo = lo.checked_add(&a).ok()?;
        hi = hi.checked_add(&b).ok()?;
    }
    Some((lo, hi))
}

fn interval_mul(items: &[Expr], depth: usize) -> Option<(Rat, Rat)> {
    let (mut lo, mut hi) = (Rat::one(), Rat::one());
    for item in items {
        let (a, b) = rat_interval(item, depth)?;
        let products = [
            lo.checked_mul(&a).ok()?,
            lo.checked_mul(&b).ok()?,
            hi.checked_mul(&a).ok()?,
            hi.checked_mul(&b).ok()?,
        ];
        lo = products.iter().min()?.clone();
        hi = products.iter().max()?.clone();
    }
    Some((lo, hi))
}

fn interval_pow_expr(base: &Expr, exp: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    // Evaluate rational exponent at most once and bound mutual `rat_interval <-> exact_eval` recursion.
    let exp_rat = exact_eval::as_rat(exp).or_else(|| {
        (depth <= 4)
            .then(|| exact_eval::constant_rational(exp))
            .flatten()
    });
    if let Some(ref k) = exp_rat
        && !k.is_integer()
        && let Some(n) = k.denom().to_i64().filter(|&d| (2..=16).contains(&d))
        && let Some(p) = k
            .numer()
            .to_i64()
            .and_then(|v| i32::try_from(v).ok())
            .filter(|v| v.unsigned_abs() <= 16)
        && let Some((lo, hi)) = nth_root_interval(&Expr::int(n), base, depth)
        && !lo.is_negative()
    {
        return if p == 1 {
            Some((lo, hi))
        } else {
            interval_pow(&lo, &hi, p)
        };
    }
    if let Some(k) = exp_rat
        && let Some(n) = k.is_integer().then(|| k.numer().to_i64()).flatten()
        && n.unsigned_abs() <= 16
    {
        let (a, b) = rat_interval(base, depth)?;
        return interval_pow(&a, &b, i32::try_from(n).ok()?);
    }
    let (b_lo, b_hi) = rat_interval(base, depth)?;
    let (e_lo, e_hi) = rat_interval(exp, depth)?;
    interval_real_pow(&b_lo, &b_hi, &e_lo, &e_hi)
}

fn interval_func(kind: FuncKind, args: &[Expr], depth: usize) -> Option<(Rat, Rat)> {
    match (kind, args) {
        (FuncKind::Root, [degree, radicand]) => nth_root_interval(degree, radicand, depth),
        (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot, [angle]) => {
            circular_bounds(kind, angle)
        }
        (FuncKind::Sqrt, [arg]) => {
            let (lo, hi) = rat_interval(arg, depth)?;
            interval_sqrt(&lo, &hi)
        }
        (FuncKind::Ln, [arg]) => {
            let (lo, hi) = rat_interval(arg, depth)?;
            interval_ln(&lo, &hi)
        }
        (FuncKind::Log10, [arg]) => {
            let (a_lo, a_hi) = rat_interval(arg, depth)?;
            let ten = Rat::from_i64(10);
            interval_log(&a_lo, &a_hi, &ten, &ten)
        }
        (FuncKind::Log, [arg, base]) => {
            let (a_lo, a_hi) = rat_interval(arg, depth)?;
            let (b_lo, b_hi) = rat_interval(base, depth)?;
            interval_log(&a_lo, &a_hi, &b_lo, &b_hi)
        }
        _ => None,
    }
}

fn interval_sqrt(lo: &Rat, hi: &Rat) -> Option<(Rat, Rat)> {
    if lo.is_negative() {
        return None;
    }
    let scale = Int::from_i64(10_000);
    let sq_scale = scale.checked_mul(&scale).ok()?;
    Some((
        sqrt_rat_bound(lo, &scale, &sq_scale, false)?,
        sqrt_rat_bound(hi, &scale, &sq_scale, true)?,
    ))
}

fn sqrt_rat_bound(r: &Rat, scale: &Int, sq_scale: &Int, round_up: bool) -> Option<Rat> {
    if r.is_zero() {
        return Some(Rat::zero());
    }
    let scaled = r.checked_mul(&Rat::from_int(sq_scale.clone())).ok()?;
    let n = scaled.numer().checked_div_euclid(&scaled.denom()).ok()?;
    let mut root = int_isqrt(&n)?;
    let exact = root.checked_mul(&root).ok()? == n && scaled.is_integer();
    if round_up && !exact {
        root = root.checked_add(&Int::one()).ok()?;
    }
    Rat::new(root, scale.clone()).ok()
}

fn int_isqrt(n: &Int) -> Option<Int> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() || n.is_one() {
        return Some(n.clone());
    }
    let bits = n.bit_len() / 2 + 1;
    let mut high = Int::one();
    let two = Int::from_i64(2);
    for _ in 0..bits {
        high = high.checked_mul(&two).ok()?;
    }
    let mut low = Int::zero();
    let one = Int::one();
    while low.checked_add(&one).ok()? < high {
        let mid = low.checked_add(&high).ok()?.checked_div_euclid(&two).ok()?;
        if mid.checked_mul(&mid).ok()? <= *n {
            low = mid;
        } else {
            high = mid;
        }
    }
    Some(low)
}

/// Certified bounds for `ln(x)` using `1 - 1/x <= ln(x) <= x - 1` for all `x > 0`.
fn interval_ln(lo: &Rat, hi: &Rat) -> Option<(Rat, Rat)> {
    if !lo.is_positive() {
        return None;
    }
    let lower = Rat::one()
        .checked_sub(&Rat::one().checked_div(lo).ok()?)
        .ok()?;
    let upper = hi.checked_sub(&Rat::one()).ok()?;
    Some((lower, upper))
}

fn interval_log(a_lo: &Rat, a_hi: &Rat, b_lo: &Rat, b_hi: &Rat) -> Option<(Rat, Rat)> {
    let (ln_a_lo, ln_a_hi) = interval_ln(a_lo, a_hi)?;
    let (ln_b_lo, ln_b_hi) = interval_ln(b_lo, b_hi)?;
    if !ln_b_lo.is_positive() && !ln_b_hi.is_negative() {
        return None;
    }
    let quotients = [
        ln_a_lo.checked_div(&ln_b_lo).ok()?,
        ln_a_lo.checked_div(&ln_b_hi).ok()?,
        ln_a_hi.checked_div(&ln_b_lo).ok()?,
        ln_a_hi.checked_div(&ln_b_hi).ok()?,
    ];
    Some((
        quotients.iter().min()?.clone(),
        quotients.iter().max()?.clone(),
    ))
}

fn interval_real_pow(b_lo: &Rat, b_hi: &Rat, e_lo: &Rat, e_hi: &Rat) -> Option<(Rat, Rat)> {
    if !b_lo.is_positive() {
        return None;
    }
    if b_lo >= &Rat::one() && !e_lo.is_negative() {
        let hi_exp = e_hi
            .numer()
            .checked_div_euclid(&e_hi.denom())
            .ok()?
            .to_i64()?
            .checked_add(1)?;
        if (0..=16).contains(&hi_exp) {
            return Some((
                Rat::one(),
                b_hi.checked_pow(i32::try_from(hi_exp).ok()?).ok()?,
            ));
        }
    }
    None
}

fn interval_pow(lo: &Rat, hi: &Rat, n: i32) -> Option<(Rat, Rat)> {
    if n == 0 {
        return (lo.is_positive() || hi.is_negative()).then_some((Rat::one(), Rat::one()));
    }
    if n < 0 {
        if !lo.is_positive() && !hi.is_negative() {
            return None;
        }
        let (p_lo, p_hi) = interval_pow(lo, hi, -n)?;
        if !p_lo.is_positive() && !p_hi.is_negative() {
            return None;
        }
        return Some((
            Rat::one().checked_div(&p_hi).ok()?,
            Rat::one().checked_div(&p_lo).ok()?,
        ));
    }
    let a = lo.checked_pow(n).ok()?;
    let b = hi.checked_pow(n).ok()?;
    if n % 2 == 0 && lo.is_negative() && hi.is_positive() {
        Some((Rat::zero(), a.max(b)))
    } else if a <= b {
        Some((a, b))
    } else {
        Some((b, a))
    }
}

// Monotone bisection gives outward rational bounds even for irrational roots.
fn nth_root_interval(degree: &Expr, radicand: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    let n = i32::try_from(exact_eval::as_int(degree)?.to_i64()?).ok()?;
    if !(2..=16).contains(&n) {
        return None;
    }
    let (a, b) = rat_interval(radicand, depth)?;
    if a.is_negative() && n % 2 == 0 {
        return None;
    }
    let bracket = |x: Rat| -> Option<(Rat, Rat)> {
        let v = x.abs();
        let mut lo = Rat::zero();
        let mut hi = v.clone().max(Rat::one());
        for _ in 0..32 {
            let mid = lo
                .checked_add(&hi)
                .ok()?
                .checked_div(&Rat::from_i64(2))
                .ok()?;
            if mid.checked_pow(n).ok()? <= v {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        Some(if x.is_negative() {
            (hi.neg_val(), lo.neg_val())
        } else {
            (lo, hi)
        })
    };
    Some((bracket(a)?.0, bracket(b)?.1))
}

fn cos_taylor_bound(t: &Rat, include_sixth: bool) -> Option<Rat> {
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

// Certified alternating Taylor bounds for sin(pi * u) on u in [0, 1/2], split at pi/4.
fn sin_pi_unit_bounds(u: &Rat) -> Option<(Rat, Rat)> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let quarter = Rat::new(Int::one(), Int::from_i64(4)).ok()?;
    let sixth = Rat::new(Int::one(), Int::from_i64(6)).ok()?;
    if u.is_zero() {
        return Some((Rat::zero(), Rat::zero()));
    }
    if *u == half {
        return Some((Rat::one(), Rat::one()));
    }
    if *u == sixth {
        return Some((half.clone(), half));
    }
    let pi_lo = Rat::new(Int::from_i64(314_159), Int::from_i64(100_000)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(314_160), Int::from_i64(100_000)).ok()?;
    if *u <= quarter {
        let (tl, th) = (pi_lo.checked_mul(u).ok()?, pi_hi.checked_mul(u).ok()?);
        let c6 = Rat::from_i64(6);
        let lo = tl
            .checked_sub(&tl.checked_pow(3).ok()?.checked_div(&c6).ok()?)
            .ok()?;
        let hi = th
            .checked_sub(&th.checked_pow(3).ok()?.checked_div(&c6).ok()?)
            .ok()?
            .checked_add(
                &th.checked_pow(5)
                    .ok()?
                    .checked_div(&Rat::from_i64(120))
                    .ok()?,
            )
            .ok()?;
        return Some((lo, hi));
    }
    let w = half.checked_sub(u).ok()?;
    let (tl, th) = (pi_lo.checked_mul(&w).ok()?, pi_hi.checked_mul(&w).ok()?);
    Some((cos_taylor_bound(&th, true)?, cos_taylor_bound(&tl, false)?))
}

fn circular_bounds(kind: FuncKind, angle: &Expr) -> Option<(Rat, Rat)> {
    let r = super::trig_equiv_angles::pi_multiple(angle)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let sin = |v: &Rat| -> Option<(Rat, Rat)> {
        let period = v.denom().checked_mul(&Int::from_i64(2)).ok()?;
        let rem = Rat::new(
            v.numer().checked_rem_euclid(&period).ok()?,
            v.denom().clone(),
        )
        .ok()?;
        let neg = rem >= Rat::one();
        let q = if neg {
            rem.checked_sub(&Rat::one()).ok()?
        } else {
            rem
        };
        let u = q.clone().min(Rat::one().checked_sub(&q).ok()?);
        let (lo, hi) = sin_pi_unit_bounds(&u)?;
        Some(if neg {
            (hi.neg_val(), lo.neg_val())
        } else {
            (lo, hi)
        })
    };
    let s = sin(&r)?;
    let c = sin(&r.checked_add(&half).ok()?)?;
    let ((a, b), (u, v)) = match kind {
        FuncKind::Sin => return Some(s),
        FuncKind::Cos => return Some(c),
        FuncKind::Tan => (s, c),
        FuncKind::Cot => (c, s),
        _ => return None,
    };
    if !u.is_positive() && !v.is_negative() {
        return None;
    }
    let quotients = [
        a.checked_div(&u).ok()?,
        a.checked_div(&v).ok()?,
        b.checked_div(&u).ok()?,
        b.checked_div(&v).ok()?,
    ];
    Some((
        quotients.iter().min()?.clone(),
        quotients.iter().max()?.clone(),
    ))
}

#[cfg(test)]
mod budget_tests {
    use super::*;
    #[test]
    fn excessive_upper_exponents_are_not_certificates() {
        let power = Expr::pow(Expr::int(2), Expr::int(i64::MAX));
        assert!(rat_interval(&power, 0).is_none());
    }
}
