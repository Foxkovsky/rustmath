//! Exact sine/cosine values on the `pi/12` grid.

use crate::ast::{Expr, FuncKind, Unsupported, literal};
use crate::num::{Int, Rat};

use super::super::eval::to_unsupported;
use super::QuadSurd;

fn rational_surd(num: i64, den: i64) -> Result<QuadSurd, Unsupported> {
    let value = Rat::new(Int::from_i64(num), Int::from_i64(den)).map_err(to_unsupported)?;
    Ok(QuadSurd::from_rat(&value))
}

/// Builds `num * sqrt(radicand) / 2` used by the special-angle table.
fn sqrt_over_two(num: i64, radicand: i64) -> Result<QuadSurd, Unsupported> {
    let root = QuadSurd::from_sqrt_int(&Int::from_i64(radicand))?;
    root.checked_mul(&rational_surd(num, 2)?)
}

/// Returns `(sin, cos)` for a `pi/12` grid index in `[0, 24)`.
pub(crate) fn sin_cos(index: usize) -> Result<Option<(QuadSurd, QuadSurd)>, Unsupported> {
    let pair = match index {
        0 => (rational_surd(0, 1)?, rational_surd(1, 1)?),
        2 => (rational_surd(1, 2)?, sqrt_over_two(1, 3)?),
        3 => (sqrt_over_two(1, 2)?, sqrt_over_two(1, 2)?),
        4 => (sqrt_over_two(1, 3)?, rational_surd(1, 2)?),
        6 => (rational_surd(1, 1)?, rational_surd(0, 1)?),
        8 => (sqrt_over_two(1, 3)?, rational_surd(-1, 2)?),
        9 => (sqrt_over_two(1, 2)?, sqrt_over_two(-1, 2)?),
        10 => (rational_surd(1, 2)?, sqrt_over_two(-1, 3)?),
        12 => (rational_surd(0, 1)?, rational_surd(-1, 1)?),
        14 => (rational_surd(-1, 2)?, sqrt_over_two(-1, 3)?),
        15 => (sqrt_over_two(-1, 2)?, sqrt_over_two(-1, 2)?),
        16 => (sqrt_over_two(-1, 3)?, rational_surd(-1, 2)?),
        18 => (rational_surd(-1, 1)?, rational_surd(0, 1)?),
        20 => (sqrt_over_two(-1, 3)?, rational_surd(1, 2)?),
        21 => (sqrt_over_two(-1, 2)?, sqrt_over_two(1, 2)?),
        22 => (rational_surd(-1, 2)?, sqrt_over_two(1, 3)?),
        _ => return Ok(None),
    };
    Ok(Some(pair))
}

/// Reduces `value` modulo `2` into `[0, 2)` without floating point.
pub(crate) fn reduce_mod_two(value: &Rat) -> Result<Rat, Unsupported> {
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

pub(crate) fn cos_pi(value: &Rat) -> Option<QuadSurd> {
    let i = twelfth(&reduce_mod_two(value).ok()?)?;
    Some(sin_cos(i).ok()??.1)
}

/// Returns the index of `value` on the `pi/12` grid, when it lies on it.
pub(crate) fn twelfth(value: &Rat) -> Option<usize> {
    if !matches!(value.denom().to_i64()?, 1 | 2 | 3 | 4 | 6 | 12) {
        return None;
    }
    let scaled = value.numer().checked_mul(&Int::from_i64(12)).ok()?;
    let index = scaled.checked_div_exact(&value.denom()).ok()??.to_i64()?;
    (0..24).contains(&index).then_some(index as usize)
}

pub(crate) fn is_rational(value: &QuadSurd, num: i64, den: i64) -> bool {
    value.b().is_zero()
        && value.a().numer().to_i64() == Some(num)
        && value.a().denom().to_i64() == Some(den)
}

pub(crate) fn is_radical(value: &QuadSurd, num: i64, den: i64, radicand: i64) -> bool {
    value.a().is_zero()
        && value.b().numer().to_i64() == Some(num)
        && value.b().denom().to_i64() == Some(den)
        && value.d().to_i64() == Some(radicand)
}

pub(crate) fn angle(num: i64, den: i64) -> Option<Rat> {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).ok()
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

/// Principal inverse angle in units of π.
pub(crate) fn special_inv_pi(kind: FuncKind, value: &QuadSurd) -> Option<Rat> {
    let s = asin_angle(value)?;
    match kind {
        FuncKind::Sin => Some(s),
        FuncKind::Cos => angle(1, 2)?.checked_sub(&s).ok(),
        _ => None,
    }
}

/// Each pair denotes x=b+hπ n. The two branches coincide at tangencies.
pub(crate) fn trig_eq_families(
    kind: FuncKind,
    freq: &Rat,
    u: &QuadSurd,
) -> Option<Vec<(Expr, Rat)>> {
    if !freq.is_positive() {
        return None;
    }
    let phase = special_inv_pi(kind, u)?;
    let other = if kind == FuncKind::Sin {
        Rat::one().checked_sub(&phase).ok()?
    } else {
        phase.neg_val()
    };
    let period = Rat::from_i64(2).checked_div(freq).ok()?;
    let mut out = Vec::new();
    for a in [phase, other] {
        let r = reduce_mod_two(&a).ok()?.checked_div(freq).ok()?;
        let pair = (literal::pi(&r), period.clone());
        if !out.contains(&pair) {
            out.push(pair)
        }
    }
    Some(out)
}
