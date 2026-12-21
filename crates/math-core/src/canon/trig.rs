//! Exact trigonometric, inverse-trigonometric, hyperbolic and `sign` rules.
//!
//! Only exact points are folded: arguments that are a rational multiple of
//! `pi`, exact quadratic-surd function values, and the few exact hyperbolic
//! zeros. Singular poles (`tan(pi/2)`, `cot(0)`, ...) are deliberately left
//! unreduced so domain guards and vertical asymptotes stay visible.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::{Int, Rat};

use super::eval::{as_rat, rat_to_expr, to_unsupported};
use super::powers_logs;
use super::surd::QuadSurd;

/// Canonicalizes one function application.
///
/// Roots, logarithms and `abs` are delegated to [`powers_logs`] first; the
/// remaining rules are exact trigonometry/hyperbolic points. Returns `Ok(None)`
/// when no exact rule applies, so the caller keeps the application unchanged.
pub(crate) fn canon_func(kind: FuncKind, args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    if let Some(folded) = powers_logs::canon_func(kind, args)? {
        return Ok(Some(folded));
    }
    let [arg] = args else {
        return Ok(None);
    };
    if let Some(folded) = exact_value(kind, arg)? {
        return Ok(Some(folded));
    }
    parity(kind, arg)
}

fn exact_value(kind: FuncKind, arg: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(r) = pi_multiple(arg)
        && let Some(folded) = special_angle(kind, &r)?
    {
        return Ok(Some(folded));
    }
    if let Some(angle) = inverse_angle(kind, arg)? {
        return Ok(Some(pi_mul(&angle)));
    }
    if let Some(folded) = hyperbolic(kind, arg) {
        return Ok(Some(folded));
    }
    if kind == FuncKind::Sign {
        return sign_value(arg);
    }
    Ok(None)
}

/// Reads `arg = r * pi`, covering `0`, `pi` and `c * pi` for rational `c`.
fn pi_multiple(arg: &Expr) -> Option<Rat> {
    match arg {
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Int(value) if value.is_zero() => Some(Rat::zero()),
        Expr::Mul(factors) => match factors.as_slice() {
            [coefficient, Expr::Const(MathConst::Pi)] => as_rat(coefficient),
            _ => None,
        },
        _ => None,
    }
}

/// Reduces `value` modulo `2` into `[0, 2)` without floating point.
fn reduce_mod_two(value: &Rat) -> Result<Rat, Unsupported> {
    let period = value
        .denom()
        .checked_mul(&Int::from_u64(2))
        .map_err(to_unsupported)?;
    let remainder = value
        .numer()
        .checked_rem_euclid(&period)
        .map_err(to_unsupported)?;
    Rat::new(remainder, value.denom()).map_err(to_unsupported)
}

/// Returns the index of `value` on the `pi/12` grid, when it lies on it.
fn twelfth(value: &Rat) -> Option<usize> {
    if !matches!(value.denom().to_i64()?, 1 | 2 | 3 | 4 | 6 | 12) {
        return None;
    }
    let scaled = value.numer().checked_mul(&Int::from_i64(12)).ok()?;
    let index = scaled.checked_div_exact(&value.denom()).ok()??.to_i64()?;
    (0..24).contains(&index).then_some(index as usize)
}

/// Exact `sin`/`cos` on the odd `pi/12` grid, where the value is a sum of two
/// quadratic surds and does not fit `QuadSurd`.
fn twelfth_expr(kind: FuncKind, index: usize) -> Option<Expr> {
    let sqrt = |value: i64| Expr::func(FuncKind::Sqrt, vec![Expr::int(value)]);
    let quarter = Expr::rat(1, 4);
    let plus = Expr::add(vec![sqrt(6), sqrt(2)]);
    let minus = Expr::add(vec![sqrt(6), Expr::mul(vec![Expr::int(-1), sqrt(2)])]);
    let negate = |value: Expr| Expr::mul(vec![Expr::int(-1), value]);
    let (sin, cos) = match index {
        1 => (minus, plus),
        5 => (plus.clone(), minus.clone()),
        7 => (plus, negate(minus)),
        11 => (minus, negate(plus)),
        13 => (negate(minus), negate(plus)),
        17 => (negate(plus.clone()), negate(minus.clone())),
        19 => (negate(plus), minus.clone()),
        23 => (negate(minus), plus),
        _ => return None,
    };
    let value = match kind {
        FuncKind::Sin => Expr::mul(vec![quarter, sin]),
        FuncKind::Cos => Expr::mul(vec![quarter, cos]),
        FuncKind::Tan => {
            let root = sqrt(3);
            let two = Expr::int(2);
            match index {
                1 | 13 => Expr::add(vec![two, Expr::mul(vec![Expr::int(-1), root])]),
                5 | 17 => Expr::add(vec![two, root]),
                7 | 19 => negate(Expr::add(vec![two, root])),
                11 | 23 => negate(Expr::add(vec![two, Expr::mul(vec![Expr::int(-1), root])])),
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(value)
}

fn special_angle(kind: FuncKind, r: &Rat) -> Result<Option<Expr>, Unsupported> {
    let reduced = reduce_mod_two(r)?;
    let Some(index) = twelfth(&reduced) else {
        return Ok(None);
    };
    let Some((sin, cos)) = super::trig_special::sin_cos(index)? else {
        return Ok(twelfth_expr(kind, index));
    };
    let one = QuadSurd::from_rat(&Rat::one());
    let value = match kind {
        FuncKind::Sin => sin,
        FuncKind::Cos => cos,
        FuncKind::Tan if !cos.is_zero() => sin.checked_div(&cos)?,
        FuncKind::Cot if !sin.is_zero() => cos.checked_div(&sin)?,
        FuncKind::Sec if !cos.is_zero() => one.checked_div(&cos)?,
        FuncKind::Csc if !sin.is_zero() => one.checked_div(&sin)?,
        _ => return Ok(None),
    };
    Ok(Some(value.to_expr()))
}

/// Builds the canonical expression `angle * pi`.
fn pi_mul(angle: &Rat) -> Expr {
    let pi = Expr::constant(MathConst::Pi);
    if angle.is_zero() {
        Expr::int(0)
    } else if angle.is_one() {
        pi
    } else if angle.neg_val().is_one() {
        Expr::mul(vec![Expr::int(-1), pi])
    } else {
        Expr::mul(vec![rat_to_expr(angle), pi])
    }
}

fn is_rational(value: &QuadSurd, num: i64, den: i64) -> bool {
    value.b().is_zero()
        && value.a().numer().to_i64() == Some(num)
        && value.a().denom().to_i64() == Some(den)
}

fn is_radical(value: &QuadSurd, num: i64, den: i64, radicand: i64) -> bool {
    value.a().is_zero()
        && value.b().numer().to_i64() == Some(num)
        && value.b().denom().to_i64() == Some(den)
        && value.d().to_i64() == Some(radicand)
}

fn angle(num: i64, den: i64) -> Option<Rat> {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).ok()
}

fn inverse_angle(kind: FuncKind, arg: &Expr) -> Result<Option<Rat>, Unsupported> {
    if !matches!(
        kind,
        FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Asec
            | FuncKind::Acsc
    ) {
        return Ok(None);
    }
    let Some(value) = QuadSurd::try_from_expr(arg)? else {
        return Ok(None);
    };
    let result = match kind {
        FuncKind::Asin => asin_angle(&value),
        FuncKind::Acos => acos_angle(&value),
        FuncKind::Atan => atan_angle(&value),
        FuncKind::Acot => atan_angle(&value).and_then(|a| angle(1, 2)?.checked_sub(&a).ok()),
        FuncKind::Asec if is_rational(&value, 1, 1) => angle(0, 1),
        FuncKind::Acsc if is_rational(&value, 1, 1) => angle(1, 2),
        _ => None,
    };
    Ok(result)
}

fn asin_angle(value: &QuadSurd) -> Option<Rat> {
    if is_rational(value, 0, 1) {
        angle(0, 1)
    } else if is_rational(value, 1, 2) {
        angle(1, 6)
    } else if is_radical(value, 1, 2, 2) {
        angle(1, 4)
    } else if is_radical(value, 1, 2, 3) {
        angle(1, 3)
    } else if is_rational(value, 1, 1) {
        angle(1, 2)
    } else if is_rational(value, -1, 2) {
        angle(-1, 6)
    } else if is_radical(value, -1, 2, 2) {
        angle(-1, 4)
    } else if is_radical(value, -1, 2, 3) {
        angle(-1, 3)
    } else if is_rational(value, -1, 1) {
        angle(-1, 2)
    } else {
        None
    }
}

fn acos_angle(value: &QuadSurd) -> Option<Rat> {
    if is_rational(value, 1, 1) {
        angle(0, 1)
    } else if is_radical(value, 1, 2, 3) {
        angle(1, 6)
    } else if is_radical(value, 1, 2, 2) {
        angle(1, 4)
    } else if is_rational(value, 1, 2) {
        angle(1, 3)
    } else if is_rational(value, 0, 1) {
        angle(1, 2)
    } else if is_rational(value, -1, 2) {
        angle(2, 3)
    } else if is_radical(value, -1, 2, 2) {
        angle(3, 4)
    } else if is_radical(value, -1, 2, 3) {
        angle(5, 6)
    } else if is_rational(value, -1, 1) {
        angle(1, 1)
    } else {
        None
    }
}

fn atan_angle(value: &QuadSurd) -> Option<Rat> {
    if is_rational(value, 0, 1) {
        angle(0, 1)
    } else if is_rational(value, 1, 1) {
        angle(1, 4)
    } else if is_radical(value, 1, 1, 3) {
        angle(1, 3)
    } else if is_radical(value, 1, 3, 3) {
        angle(1, 6)
    } else if is_rational(value, -1, 1) {
        angle(-1, 4)
    } else if is_radical(value, -1, 1, 3) {
        angle(-1, 3)
    } else if is_radical(value, -1, 3, 3) {
        angle(-1, 6)
    } else {
        None
    }
}

fn hyperbolic(kind: FuncKind, arg: &Expr) -> Option<Expr> {
    let zero = matches!(arg, Expr::Int(value) if value.is_zero());
    let one = matches!(arg, Expr::Int(value) if value.is_one());
    match kind {
        FuncKind::Sinh
        | FuncKind::Tanh
        | FuncKind::Asinh
        | FuncKind::Atanh
        | FuncKind::Erf
        | FuncKind::Si
        | FuncKind::FresnelS
        | FuncKind::FresnelC
            if zero =>
        {
            Some(Expr::int(0))
        }
        FuncKind::Cosh | FuncKind::Sech if zero => Some(Expr::int(1)),
        FuncKind::Acosh if one => Some(Expr::int(0)),
        _ => None,
    }
}

fn sign_value(arg: &Expr) -> Result<Option<Expr>, Unsupported> {
    if matches!(arg, Expr::Const(MathConst::Pi | MathConst::E)) {
        return Ok(Some(Expr::int(1)));
    }
    let Some(value) = QuadSurd::try_from_expr(arg)? else {
        return Ok(None);
    };
    let sign = match value.sign_real()? {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    };
    Ok(Some(Expr::int(sign)))
}

/// Rewrites `f(u)^-1` to its reciprocal trig function for a symbolic argument.
///
/// Constant arguments keep the raw power so an exact pole such as `1/tan(pi/2)`
/// is never folded into a finite value.
pub(crate) fn reciprocal_power(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if !matches!(exponent, Expr::Int(value) if value.to_i64() == Some(-1)) {
        return None;
    }
    let Expr::Func(kind, args) = base else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    if arg.free_symbols().is_empty() {
        return None;
    }
    let reciprocal = match kind {
        FuncKind::Tan => FuncKind::Cot,
        FuncKind::Cot => FuncKind::Tan,
        FuncKind::Sin => FuncKind::Csc,
        FuncKind::Cos => FuncKind::Sec,
        _ => return None,
    };
    Some(Expr::func(reciprocal, vec![arg.clone()]))
}

/// Rewrites every reciprocal trig power in `expr`.
///
/// Kept out of the general `canon` power rules so powers of one base still
/// combine for calculus and ODE normalization.
pub(crate) fn rewrite_reciprocals(expr: &Expr) -> Expr {
    rewrite_reciprocals_at(expr, 0)
}

fn rewrite_reciprocals_at(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Pow(base, exponent) => {
            let base = rewrite_reciprocals_at(base, next);
            let exponent = rewrite_reciprocals_at(exponent, next);
            reciprocal_power(&base, &exponent).unwrap_or_else(|| Expr::pow(base, exponent))
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| rewrite_reciprocals_at(item, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| rewrite_reciprocals_at(item, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|item| rewrite_reciprocals_at(item, next))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            rewrite_reciprocals_at(left, next),
            rewrite_reciprocals_at(right, next),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| rewrite_reciprocals_at(item, next))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Applies `f(-u) -> -f(u)` (odd) and `f(-u) -> f(u)` (even).
fn parity(kind: FuncKind, arg: &Expr) -> Result<Option<Expr>, Unsupported> {
    let odd = matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Csc
            | FuncKind::Asin
            | FuncKind::Atan
            | FuncKind::Sinh
            | FuncKind::Tanh
            | FuncKind::Coth
            | FuncKind::Csch
            | FuncKind::Asinh
            | FuncKind::Atanh
            | FuncKind::Sign
    );
    let even = matches!(
        kind,
        FuncKind::Cos | FuncKind::Sec | FuncKind::Cosh | FuncKind::Sech
    );
    if !odd && !even {
        return Ok(None);
    }
    let Some(positive) = strip_negative(arg) else {
        return Ok(None);
    };
    let inner = Expr::func(kind, vec![positive]);
    if even {
        return Ok(Some(inner));
    }
    Ok(Some(Expr::mul(vec![Expr::int(-1), inner])))
}

/// Returns `u` for an argument `c * u` whose leading rational `c` is negative.
fn strip_negative(arg: &Expr) -> Option<Expr> {
    match arg {
        Expr::Int(value) if value.is_negative() => Some(Expr::Int(value.abs())),
        Expr::Rat(value) if value.is_negative() => Some(rat_to_expr(&value.abs())),
        Expr::Mul(factors) => {
            let (first, rest) = factors.split_first()?;
            let magnitude = match first {
                Expr::Int(value) if value.is_negative() => Expr::Int(value.abs()),
                Expr::Rat(value) if value.is_negative() => rat_to_expr(&value.abs()),
                _ => return None,
            };
            let mut positive = Vec::with_capacity(factors.len());
            positive.push(magnitude);
            positive.extend(rest.iter().cloned());
            Some(Expr::mul(positive))
        }
        _ => None,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn call(kind: FuncKind, name: &str) -> Expr {
        Expr::func(kind, vec![Expr::sym(name)])
    }

    fn reciprocal(kind: FuncKind, name: &str) -> Expr {
        Expr::pow(call(kind, name), Expr::int(-1))
    }

    #[test]
    fn reciprocal_powers_become_cot_tan_csc_sec() {
        for (source, target) in [
            (FuncKind::Tan, FuncKind::Cot),
            (FuncKind::Cot, FuncKind::Tan),
            (FuncKind::Sin, FuncKind::Csc),
            (FuncKind::Cos, FuncKind::Sec),
        ] {
            assert_eq!(
                rewrite_reciprocals(&reciprocal(source, "x")),
                call(target, "x")
            );
        }
    }

    #[test]
    fn constant_tangent_pole_is_kept() {
        let angle = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
        let expr = Expr::pow(Expr::func(FuncKind::Tan, vec![angle]), Expr::int(-1));
        assert_eq!(rewrite_reciprocals(&expr), expr);
    }
}
