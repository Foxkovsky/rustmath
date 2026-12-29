//! Common-base exponential products & power-log inequalities reducing to `P(log_B(x)) op 0`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::{
    UniPoly,
    sign::{Comparison, Coordinates, LogTest},
};

use super::exp_subst_common::{
    const_base_primes, eval_const_rat, poly_const_ratio, prime_terms, rat_prime_vec, vec_ratio,
};

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        _ => None,
    }
}

fn find_log_x_base(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Some((arg, base)) = log_parts(expr) {
        let is_x = matches!(arg, Expr::Symbol(s) if s == var)
            || matches!(arg, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var));
        if is_x {
            let b = eval_const_rat(&base)?;
            if b.is_positive() && !b.is_one() {
                return Some(b);
            }
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_log_x_base(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_log_x_base(a, var).or_else(|| find_log_x_base(b, var))
        }
        _ => None,
    }
}

fn poly_in_log_x(expr: &Expr, var: &SymbolId, base_primes: &BTreeMap<i64, Rat>) -> Option<UniPoly> {
    if let Some(r) = eval_const_rat(expr) {
        return UniPoly::from_coeffs(vec![r]).ok();
    }
    if let Some((arg, base)) = log_parts(expr) {
        let base_ratio = vec_ratio(base_primes, &const_base_primes(&base)?)?;
        let arg_scale = match arg {
            Expr::Symbol(s) if s == var => Rat::one(),
            Expr::Func(FuncKind::Sqrt, a)
                if a.len() == 1 && matches!(&a[0], Expr::Symbol(s) if s == var) =>
            {
                Rat::new(Int::one(), Int::from_i64(2)).ok()?
            }
            _ => return None,
        };
        return UniPoly::from_coeffs(vec![Rat::zero(), arg_scale.checked_mul(&base_ratio).ok()?])
            .ok();
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold(UniPoly::zero(), |acc, x| {
            acc.checked_add(&poly_in_log_x(x, var, base_primes)?).ok()
        }),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, x| {
                acc.checked_mul(&poly_in_log_x(x, var, base_primes)?).ok()
            }),
        Expr::Pow(b, e) => {
            let k = eval_const_rat(e)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .and_then(|v| u32::try_from(v).ok())
                .filter(|&k| (1..=4).contains(&k))?;
            let base_p = poly_in_log_x(b, var, base_primes)?;
            (0..k).try_fold(UniPoly::from_coeffs(vec![Rat::one()]).ok()?, |acc, _| {
                acc.checked_mul(&base_p).ok()
            })
        }
        _ => None,
    }
}

pub(super) fn linear_in_log(left: &Expr, right: &Expr, var: &SymbolId) -> Option<()> {
    let base = find_log_x_base(left, var).or_else(|| find_log_x_base(right, var))?;
    let primes = rat_prime_vec(&base)?;
    let residual = poly_in_log_x(left, var, &primes)?
        .checked_sub(&poly_in_log_x(right, var, &primes)?)
        .ok()?;
    (residual.degree()? == 1).then_some(())
}

fn try_power_log_x(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    var: &SymbolId,
    base_r: &Rat,
    log_bp: &BTreeMap<i64, Rat>,
) -> Option<(RelOp, UniPoly)> {
    let c = eval_const_rat(rhs)?;
    if !c.is_positive() {
        return None;
    }
    let (inner, root_scale) = match lhs {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            (&a[0], Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        other => (other, Rat::one()),
    };
    let Expr::Pow(b, e) = inner else { return None };
    if !matches!(b.as_ref(), Expr::Symbol(s) if s == var) {
        return None;
    }
    let ep = poly_in_log_x(e, var, log_bp)?;
    let lhs_poly = UniPoly::from_coeffs(vec![Rat::zero(), root_scale])
        .ok()?
        .checked_mul(&ep)
        .ok()?;
    let log_c = vec_ratio(&rat_prime_vec(&c)?, log_bp)?;
    let diff = lhs_poly
        .checked_sub(&UniPoly::from_coeffs(vec![log_c]).ok()?)
        .ok()?;
    Some((
        if *base_r > Rat::one() {
            op
        } else {
            op.converse()
        },
        diff,
    ))
}

fn build_poly_log_x(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, UniPoly, Rat)> {
    let base_r = find_log_x_base(left, var).or_else(|| find_log_x_base(right, var))?;
    let log_bp = rat_prime_vec(&base_r)?;
    if let Some((eff_op, poly)) = try_power_log_x(op, left, right, var, &base_r, &log_bp)
        .or_else(|| try_power_log_x(op.converse(), right, left, var, &base_r, &log_bp))
    {
        return Some((eff_op, poly, base_r));
    }
    let mut common = None;
    let mut powers = BTreeMap::new();
    for (p, terms) in prime_terms(left, right)? {
        let poly = poly_in_log_x(&Expr::add(terms), var, &log_bp)?;
        if poly.is_zero() {
            continue;
        }
        let ratio = if let Some(ref pivot) = common {
            poly_const_ratio(&poly, pivot)?
        } else {
            if !(1..=4).contains(&poly.degree()?) {
                return None;
            }
            common = Some(poly);
            Rat::one()
        };
        powers.insert(p, ratio);
    }
    let e0 = common?;
    let effective = match crate::num::power_product::compare_to_one(&powers)? {
        core::cmp::Ordering::Greater => op,
        core::cmp::Ordering::Less => op.converse(),
        core::cmp::Ordering::Equal => return None,
    };
    Some((effective, e0, base_r))
}

/// Positive factors have the same ordering as their ratio to one.
/// The sign chart always uses the original comparison, so reverse the
/// polynomial itself when the common power product is decreasing.
pub(super) fn coordinates(problem: &Expr, var: &SymbolId) -> Option<(RelOp, Comparison)> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (effective, mut p, base) = build_poly_log_x(*op, left, right, var)?;
    if effective != *op {
        p = p.checked_neg().ok()?;
    }
    Some((
        *op,
        Comparison {
            value: Coordinates::Log(p, UniPoly::one(), base, LogTest::Sign),
            required: vec![],
        },
    ))
}
