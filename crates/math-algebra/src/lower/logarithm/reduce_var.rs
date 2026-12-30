//! Exact relations among logarithm arguments and bases. Keep the
//! original arguments available for products and reciprocal changes
//! of coordinates until both operands are known.
use super::super::exp::alg::{
    alg_binary, alg_constant_value, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_algebraic,
    is_exp_operand,
};
use super::super::exp::factored::Factored;
use super::super::{Budget, Cover, Item, Poly, Q, Result};
use super::align_base::{alg_quotient, match_power_pair, power_pairs};
use super::rat::{ConstBaseKind, LogBase, LogRat, alg_int_pow, classify_const_base};
use crate::{Binary, Fraction, LinearSolution, solve_linear};
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

fn constant_ratio(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    for (p, q) in power_pairs(base_item, arg) {
        let p_abs = p.unsigned_abs() as u32;
        let (Ok(aq), Ok(bp)) = (
            alg_int_pow(cover, arg, q, b),
            alg_int_pow(cover, base_item, p_abs, b),
        ) else {
            continue;
        };
        let Ok(ratio) = (if p > 0 {
            alg_binary(cover, op::DIV, &aq, &bp, b)
        } else {
            alg_binary(cover, op::MUL, &aq, &bp, b)
        }) else {
            continue;
        };
        if alg_constant_value(&ratio, b)?.is_some_and(|c| c.is_one()) {
            cover.power_relation((p, 0, q), b)?;
            let val = const_alg(Q::ratio(p, i64::from(q))?);
            return Ok(Some(cover.require(&val, &[arg, base_item], b)?));
        }
        if let ConstBaseKind::PrimPower(r, pg, qg) = classify_const_base(&ratio, b)?
            && pg != 0
            && pg.unsigned_abs() <= 32
            && qg <= 8
            && let Some(slope_n) = p.checked_mul(i64::from(qg))
            && let Some(den_n) = i64::from(q).checked_mul(i64::from(qg))
        {
            cover.power_relation((p, 0, q), b)?;
            return Ok(Some(Item::Log(Box::new(super::Log::Rat(
                LogRat {
                    base: LogBase::Prim(r),
                    arg_num: Box::new(copy_alg(base_item, b)?),
                    arg_den: Box::new(const_alg(Q::one())),
                    num: Poly::from_coefficients(vec![Q::from(pg), Q::from(slope_n)]),
                    den: Poly::from_coefficients(vec![Q::zero(), Q::from(den_n)]),
                    guards: vec![Poly::variable()],
                    invalid: false,
                }
                .normalize(b)?,
            )))));
        }
    }
    Ok(None)
}

/// Variable-base power-log collapse: `base^{c0 + k * log_{b_log}(N/D)} = base^{c0} * (N/D)^{k*p/q}`
/// when `base^q == b_log^p`, preserving `base > 0`, `base` domain, and `exponent` domain.
pub(in crate::lower) fn try_var_log_collapse(
    cover: &mut Cover,
    base: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Item::Log(lg) = exponent else {
        return Ok(None);
    };
    let super::Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    let (LogBase::Alg(b_log), Some((k, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if lr.invalid || !lr.guards.is_empty() || k.is_zero() {
        return Ok(None);
    }
    let Some((p, q)) = match_power_pair(cover, b_log, base, b)? else {
        return Ok(None);
    };
    let eff_k = k.mul(&Q::ratio(p, i64::from(q))?, b)?;
    let (Some((en, ed)), Some((cn, cd))) = (eff_k.exponent(), c0.exponent()) else {
        return Ok(None);
    };
    if en.unsigned_abs() > 8 || ed > 4 || cn.unsigned_abs() > 8 || cd > 4 {
        return Ok(None);
    }
    let Some(u) = alg_quotient(cover, &lr.arg_num, &lr.arg_den, b)? else {
        return Ok(None);
    };
    let Ok(u_pow) = cover.power(&u, &const_alg(eff_k), b) else {
        return Ok(None);
    };
    let raw = if c0.is_zero() {
        u_pow
    } else {
        let Ok(b_pow) = cover.power(base, &const_alg(c0), b) else {
            return Ok(None);
        };
        let Ok(prod) = alg_binary(cover, op::MUL, &b_pow, &u_pow, b) else {
            return Ok(None);
        };
        prod
    };
    if !is_algebraic(&raw) && !is_exp_operand(&raw) {
        return Ok(None);
    }
    cover.needs_sign_domain = true;
    cover.compare(base, &const_alg(Q::zero()), b)?;
    alg_domain_cuts(cover, base, b)?;
    lr.domain_cuts(cover, b)?;
    Ok(Some(cover.require(&raw, &[base, exponent], b)?))
}

/// Base-swap power-log reduction: `B^{c0 + k * log_r(r2^{p2/q2})} = B^{c0} * r2^{(k*p2/q2)*log_r(B)}`,
/// preserving `B > 0`, `B` domain, and `exponent` domain.
pub(in crate::lower) fn try_var_log_base_swap(
    cover: &mut Cover,
    base: &Item,
    exponent: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Item::Log(lg) = exponent else {
        return Ok(None);
    };
    let super::Log::Rat(lr) = lg.as_ref() else {
        return Ok(None);
    };
    let (LogBase::Prim(r), Some((k, c0))) = (&lr.base, lr.linear_parts()) else {
        return Ok(None);
    };
    if lr.invalid || !lr.guards.is_empty() || k.is_zero() {
        return Ok(None);
    }
    let Some(arg) = alg_quotient(cover, &lr.arg_num, &lr.arg_den, b)? else {
        return Ok(None);
    };
    let ConstBaseKind::PrimPower(r2, p2, q2) = classify_const_base(&arg, b)? else {
        return Ok(None);
    };
    if p2 == 0 {
        return Ok(None);
    }
    let eff_k = k.mul(&Q::ratio(p2, i64::from(q2))?, b)?;
    let Ok(log_b) = cover.logarithm(base, Some(&const_alg(r.clone())), b) else {
        return Ok(None);
    };
    let scaled_log = if is_algebraic(&log_b) {
        alg_scale(cover, &log_b, &eff_k, b)?
    } else {
        cover.log_binary(op::MUL, &const_alg(eff_k), &log_b, b)?
    };
    let Ok(exp_val) = cover.power(&const_alg(r2), &scaled_log, b) else {
        return Ok(None);
    };
    let raw = if c0.is_zero() {
        exp_val
    } else {
        let Some((cn, cd)) = c0.exponent() else {
            return Ok(None);
        };
        if cn.unsigned_abs() > 8 || cd > 4 {
            return Ok(None);
        }
        let Ok(b_pow) = cover.power(base, &const_alg(c0), b) else {
            return Ok(None);
        };
        if !is_algebraic(&b_pow) {
            return Ok(None);
        }
        Item::Factored(Box::new(Factored::combine(op::MUL, &b_pow, &exp_val, b)?))
    };
    cover.needs_sign_domain = true;
    cover.compare(base, &const_alg(Q::zero()), b)?;
    alg_domain_cuts(cover, base, b)?;
    lr.domain_cuts(cover, b)?;
    Ok(Some(raw))
}

pub(super) fn read_var_base_log(
    cover: &mut Cover,
    arg: &Item,
    base_item: &Item,
    b: &mut Budget,
) -> Result<Item> {
    if let Some(res) = constant_ratio(cover, arg, base_item, b)? {
        return Ok(res);
    }
    let base = LogBase::Alg(Box::new(copy_alg(base_item, b)?));
    Ok(LogRat::atom(
        base,
        copy_alg(arg, b)?,
        Poly::variable(),
        Poly::one(),
        Vec::new(),
    ))
}

// The logarithmic derivative turns a proposed power identity into
// a linear system over the rationals. A constant factor disappears
// under differentiation, so the final equality check is essential.
fn log_derivative(f: &Fraction, b: &mut Budget) -> Result<Fraction> {
    f.derivative(b)?.combine(Binary::Divide, f, b)
}

fn relation_coefficients(
    x: &Fraction,
    y: &Fraction,
    z: &Fraction,
    b: &mut Budget,
) -> Result<Option<(i64, i64, u32)>> {
    let (a, d, e) = (
        log_derivative(x, b)?,
        log_derivative(y, b)?,
        log_derivative(z, b)?,
    );
    let cross = |v: &Fraction, s: &Fraction, t: &Fraction, b: &mut Budget| {
        v.numerator()
            .mul(s.denominator(), b)?
            .mul(t.denominator(), b)
    };
    let rhs = cross(&a, &d, &e, b)?;
    let left = cross(&d, &a, &e, b)?;
    let right = cross(&e, &a, &d, b)?;
    let rows = [&rhs, &left, &right]
        .iter()
        .map(|p| p.coefficients().len())
        .max()
        .unwrap_or(0);
    if rows < 2 {
        return Ok(None);
    }
    b.reserve(rows.saturating_mul(size_of::<Vec<Q>>() + 3 * size_of::<Q>()))?;
    let matrix = (0..rows)
        .map(|i| vec![left.coefficient(i), right.coefficient(i)])
        .collect::<Vec<_>>();
    let values = (0..rows).map(|i| rhs.coefficient(i)).collect::<Vec<_>>();
    let LinearSolution::Affine {
        origin, directions, ..
    } = solve_linear(&matrix, &values, b)?
    else {
        return Ok(None);
    };
    if !directions.is_empty() {
        return Ok(None);
    }
    let [r, s] = origin.as_slice() else {
        return Ok(None);
    };
    let (Some((p, u)), Some((k, v))) = (r.exponent(), s.exponent()) else {
        return Ok(None);
    };
    if u > 16 || v > 16 {
        return Ok(None);
    }
    let q = u / u.gcd(v) * v;
    let (Some(p), Some(k)) = (
        p.checked_mul(i64::from(q / u)),
        k.checked_mul(i64::from(q / v)),
    ) else {
        return Ok(None);
    };
    Ok(
        (q <= 16 && (1..=16).contains(&p.unsigned_abs()) && (1..=16).contains(&k.unsigned_abs()))
            .then_some((p, k, q)),
    )
}

pub(super) fn shifted_relation(
    base: &Item,
    a: (&Item, &Item),
    d: (&Item, &Item),
    b: &mut Budget,
) -> Result<Option<(i64, i64, u32)>> {
    let Ok(z) = base.plain() else { return Ok(None) };
    let ratio =
        |(n, d): (&Item, &Item), b: &mut Budget| n.plain()?.combine(Binary::Divide, d.plain()?, b);
    let (x, y) = (ratio(a, b)?, ratio(d, b)?);
    if [&x, &y, z]
        .iter()
        .any(|f| f.nowhere() || f.numerator().is_zero())
    {
        return Ok(None);
    }
    let Some((p, k, q)) = relation_coefficients(&x, &y, z, b)? else {
        return Ok(None);
    };
    let lhs = x.pow(i64::from(q), b)?;
    let rhs = y.pow(p, b)?.combine(Binary::Multiply, &z.pow(k, b)?, b)?;
    Ok(
        (lhs.numerator() == rhs.numerator() && lhs.denominator() == rhs.denominator())
            .then_some((p, k, q)),
    )
}
