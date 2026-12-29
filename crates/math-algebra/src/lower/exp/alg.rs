//! Algebraic-operand helpers shared by `Exp`, `VarExp`, and `Factored` in `math-algebra`.
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Q, Result};
use super::poly::{MAX_ALIGN_SCALE, MAX_SHIFT};
use crate::Binary;
use math_kernel::op;

pub(in crate::lower) fn is_algebraic(item: &Item) -> bool {
    matches!(
        item,
        Item::Value(_, _) | Item::SameBase(_) | Item::Quadratic(_)
    )
}

pub(in crate::lower) fn copy_alg(item: &Item, b: &mut Budget) -> Result<Item> {
    match item {
        Item::Value(f, x) => Ok(Item::Value(*f, x.duplicate(b)?)),
        Item::SameBase(x) => Ok(Item::SameBase(Box::new(x.duplicate(b)?))),
        Item::Quadratic(x) => Ok(Item::Quadratic(Box::new(x.duplicate(b)?))),
        _ => Err(Error::Unsupported("expected an algebraic operand")),
    }
}

pub(in crate::lower) fn const_alg(q: Q) -> Item {
    Item::Value(Form::PLAIN, Fraction::constant(q))
}

pub(super) fn zero_alg() -> Item {
    const_alg(Q::zero())
}

/// Returns `Some(c)` when `item` is a globally constant plain rational `c`
/// (ignoring nonconstant guards, which stay tracked in `Cover`).
pub(in crate::lower) fn plain_const_value(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    let Item::Value(Form::PLAIN, f) = item else {
        return Ok(None);
    };
    if f.nowhere() || !f.numerator().is_constant() || !f.denominator().is_constant() {
        return Ok(None);
    }
    let n = f.numerator().coefficient(0);
    let d = f.denominator().coefficient(0);
    if d.is_zero() {
        return Ok(None);
    }
    Ok(Some(n.div(&d, b)?))
}

/// Returns `Some(c)` only when `item` is a strict constant with NO domain guards.
pub(super) fn strict_const(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    let Item::Value(Form::PLAIN, f) = item else {
        return Ok(None);
    };
    f.as_scalar(b)
}

pub(in crate::lower) fn alg_domain_cuts(
    cover: &mut Cover,
    item: &Item,
    b: &mut Budget,
) -> Result<()> {
    match item {
        Item::Value(_, f) => {
            cover.domain(f, b)?;
            if !matches!(item, Item::Value(Form::PLAIN, _)) {
                cover.add(f.numerator(), b)?;
                cover.needs_sign_domain = true;
            }
            Ok(())
        }
        Item::SameBase(sb) => {
            cover.needs_sign_domain = true;
            sb.domain_cuts(cover, b)
        }
        Item::Quadratic(q) => {
            cover.needs_sign_domain = true;
            q.cuts(cover, b)
        }
        _ => Err(Error::Unsupported("expected an algebraic operand")),
    }
}

pub(in crate::lower) fn alg_binary(
    cover: &mut Cover,
    name: &str,
    a: &Item,
    d: &Item,
    b: &mut Budget,
) -> Result<Item> {
    if let (Item::Value(Form::PLAIN, x), Item::Value(Form::PLAIN, y)) = (a, d) {
        let bin = match name {
            op::ADD => Binary::Add,
            op::SUB => Binary::Subtract,
            op::MUL => Binary::Multiply,
            op::DIV => Binary::Divide,
            _ => return Err(Error::Unsupported("unsupported algebraic op")),
        };
        return Ok(Item::Value(Form::PLAIN, x.combine(bin, y, b)?));
    }
    cover.call_binary_extended(name, a, d, b)
}

pub(in crate::lower) fn alg_scale(
    cover: &mut Cover,
    item: &Item,
    k: &Q,
    b: &mut Budget,
) -> Result<Item> {
    if k.is_one() {
        return copy_alg(item, b);
    }
    let c = const_alg(k.clone());
    alg_binary(cover, op::MUL, &c, item, b)
}

pub(super) fn alg_add_const(cover: &mut Cover, item: &Item, c: &Q, b: &mut Budget) -> Result<Item> {
    if c.is_zero() {
        return copy_alg(item, b);
    }
    let k = const_alg(c.clone());
    alg_binary(cover, op::ADD, item, &k, b)
}

/// For a polynomial `p(x) = p_0 + ...` (monic denominator 1), splits off `n = floor(p_0)`
/// when `n != 0` and `|n| <= MAX_SHIFT`, keeping all original guards of `f`.
pub(super) fn split_floor_shift(item: &Item, b: &mut Budget) -> Result<(Item, i64)> {
    let Item::Value(Form::PLAIN, f) = item else {
        return Ok((copy_alg(item, b)?, 0));
    };
    if f.nowhere() || !f.denominator().is_one() || f.numerator().is_constant() {
        return Ok((copy_alg(item, b)?, 0));
    }
    let c0 = f.numerator().coefficient(0);
    let Some(n) = floor_i64(&c0, b)? else {
        return Ok((copy_alg(item, b)?, 0));
    };
    if n == 0 || n.unsigned_abs() > MAX_SHIFT as u64 {
        return Ok((copy_alg(item, b)?, 0));
    }
    let shifted = f.combine(Binary::Subtract, &Fraction::constant(Q::from(n)), b)?;
    Ok((Item::Value(Form::PLAIN, shifted), n))
}

fn floor_i64(q: &Q, b: &mut Budget) -> Result<Option<i64>> {
    if let Some(n) = q.integer() {
        return Ok(Some(n));
    }
    let Some(near) = q.nearest_i64(b)? else {
        return Ok(None);
    };
    let candidate = if *q < Q::from(near) {
        near.checked_sub(1)
    } else {
        Some(near)
    };
    let Some(n) = candidate else {
        return Ok(None);
    };
    let lo = Q::from(n);
    let hi = Q::from(n.saturating_add(1));
    Ok((*q >= lo && *q < hi).then_some(n))
}

fn rational_affine(f1: &Fraction, f2: &Fraction, b: &mut Budget) -> Result<Option<(Q, Q)>> {
    if f1.nowhere() || f2.nowhere() {
        return Ok(None);
    }
    let (p1, q1) = (f1.numerator(), f1.denominator());
    let (p2, q2) = (f2.numerator(), f2.denominator());
    if q1 != q2 {
        return Ok(None);
    }
    let max_d = p1
        .degree()
        .unwrap_or(0)
        .max(q1.degree().unwrap_or(0))
        .max(p2.degree().unwrap_or(0));
    let i0 = q1.degree().unwrap_or(0);
    let (p1_0, p2_0) = (p1.coefficient(i0), p2.coefficient(i0));
    let mut pivot = None;
    for j in 0..=max_d {
        if j == i0 {
            continue;
        }
        b.work(1)?;
        let qj = q1.coefficient(j);
        let delta = p1.coefficient(j).sub(&p1_0.mul(&qj, b)?, b)?;
        if !delta.is_zero() {
            pivot = Some((j, qj, delta));
            break;
        }
    }
    let Some((j, qj, delta)) = pivot else {
        return Ok(None);
    };
    let alpha = p2
        .coefficient(j)
        .sub(&p2_0.mul(&qj, b)?, b)?
        .div(&delta, b)?;
    if alpha.is_zero() {
        return Ok(None);
    }
    let beta = p2_0.sub(&alpha.mul(&p1_0, b)?, b)?;
    let expected = p1.scale(&alpha, b)?.add(&q1.scale(&beta, b)?, b)?;
    Ok((expected == *p2).then_some((alpha, beta)))
}

/// Checks if `f2 == alpha * f1 + beta` (`alpha != 0`, bounded rational numerator/denominator).
pub(super) fn affine_relation(
    cover: &mut Cover,
    f1: &Item,
    f2: &Item,
    b: &mut Budget,
) -> Result<Option<(Q, Q)>> {
    if let (Item::Value(Form::PLAIN, x), Item::Value(Form::PLAIN, y)) = (f1, f2) {
        let Some((a, beta)) = rational_affine(x, y, b)? else {
            return Ok(None);
        };
        let Some((u, v)) = a.exponent() else {
            return Ok(None);
        };
        if u.unsigned_abs() > u64::from(MAX_ALIGN_SCALE) || v > MAX_ALIGN_SCALE {
            return Ok(None);
        }
        return Ok(Some((a, beta)));
    }
    for (num, den) in [(1, 1), (-1, 1), (2, 1), (-2, 1), (1, 2), (-1, 2)] {
        let alpha = Q::ratio(num, den)?;
        let Ok(scaled) = alg_scale(cover, f1, &alpha, b) else {
            continue;
        };
        let Ok(diff) = alg_binary(cover, op::SUB, f2, &scaled, b) else {
            continue;
        };
        if let Some(beta) = alg_constant_value(&diff, b)? {
            return Ok(Some((alpha, beta)));
        }
    }
    Ok(None)
}

/// Returns `Some(c)` if `item` simplifies identically to constant `c` on its branches.
pub(in crate::lower) fn alg_constant_value(item: &Item, b: &mut Budget) -> Result<Option<Q>> {
    if let Some(c) = plain_const_value(item, b)? {
        return Ok(Some(c));
    }
    if let Item::SameBase(sb) = item {
        let mut val: Option<Q> = None;
        for br in [&sb.pos, &sb.neg].into_iter().flatten() {
            if !br.num.is_constant() || !br.den.is_constant() {
                return Ok(None);
            }
            let c = br.num.coefficient(0).div(&br.den.coefficient(0), b)?;
            if val.as_ref().is_some_and(|v| v != &c) {
                return Ok(None);
            }
            val = Some(c);
        }
        if let Some(z) = &sb.zero
            && val.as_ref().is_some_and(|v| v != z)
        {
            return Ok(None);
        }
        return Ok(val.or_else(|| sb.zero.clone()));
    }
    if let Item::Quadratic(q) = item {
        return q.constant_rational(b);
    }
    Ok(None)
}

pub(super) fn poly_is_const_zero_item(item: &Item, b: &mut Budget) -> Result<bool> {
    Ok(alg_constant_value(item, b)?.is_some_and(|c| c.is_zero()))
}
