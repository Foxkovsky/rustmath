//! Exact holomorphic polynomial and trigonometric identity checker over `C`.
//!
//! Works in `Q[vars, i, cos(u), sin(u)] / (i^2 + 1, sin^2(u) + cos^2(u) - 1)`.
//! Strictly rejects real-only operators (`abs`, `sqrt`, `root`, `sign`, `ln`,
//! `log`, non-integer powers) so zero real-only rules leak into `BaseSet::Complex`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::{Monomial, MultiPoly};

use super::eval::contains_real_only_op;
use super::exact_eval;

const MAX_DEPTH: usize = 32;
const MAX_TERMS: usize = 256;

const IMAG_ATOM: &str = "\u{1}imag";

type Frac = (MultiPoly, MultiPoly);
pub(super) fn tends_to_zero(e: &Expr, n: &SymbolId) -> Option<bool> {
    fn rational(e: &Expr, n: &SymbolId) -> bool {
        match e {
            Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::I) => true,
            Expr::Symbol(v) => v == n,
            Expr::Add(v) | Expr::Mul(v) => v.iter().all(|e| rational(e, n)),
            Expr::Pow(b, k) => exact_eval::as_int(k).is_some() && rational(b, n),
            _ => false,
        }
    }
    if !rational(e, n) || n == &SymbolId::new(IMAG_ATOM) {
        return None;
    }
    let (a, b) = to_frac(e, 0)?;
    let (a, b) = (reduce(&a)?, reduce(&b)?);
    let index = SymbolId::new(format!("v:{n}"));
    Some(!b.is_zero() && (a.is_zero() || a.degree_in(&index) < b.degree_in(&index)))
}

/// True when `expr` contains `Infinity`, `Opaque`, `0^k` (`k <= 0`), or a closed trig/hyp pole.
pub(crate) fn has_undefined_complex_atom(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return true;
    }
    match expr {
        Expr::Const(MathConst::Infinity) | Expr::Opaque(_) => true,
        Expr::Pow(base, exp)
            if exact_eval::as_int(exp).is_some_and(|k| !k.is_positive())
                && (super::eval::constant_value(base).is_some_and(|v| v.is_zero())
                    || to_frac(base, 0)
                        .and_then(|(n, _)| reduce(&n))
                        .is_some_and(|p| p.is_zero())) =>
        {
            true
        }
        Expr::Func(
            kind @ (FuncKind::Tan
            | FuncKind::Sec
            | FuncKind::Cot
            | FuncKind::Csc
            | FuncKind::Coth
            | FuncKind::Csch),
            args,
        ) if args.len() == 1 && super::trig_equiv_angles::is_closed_pole(*kind, &args[0]) => true,
        _ => expr.any_child(|c| has_undefined_complex_atom(c, depth + 1)),
    }
}

/// Proves `left == right` over `C` via `i^2 = -1` and holomorphic `sin^2(u) + cos^2(u) = 1`.
pub(crate) fn complex_poly_trig_zero(left: &Expr, right: &Expr) -> bool {
    if !(contains_i(left) || contains_i(right)) {
        return false;
    }
    if contains_real_only_op(left) || contains_real_only_op(right) {
        return false;
    }
    let (Some(lhs), Some(rhs)) = (to_frac(left, 0), to_frac(right, 0)) else {
        return false;
    };
    let (Some(ld), Some(rd)) = (reduce(&lhs.1), reduce(&rhs.1)) else {
        return false;
    };
    if ld.is_zero() || rd.is_zero() {
        return false;
    }
    let (Ok(cl), Ok(cr)) = (lhs.0.checked_mul(&rhs.1), rhs.0.checked_mul(&lhs.1)) else {
        return false;
    };
    cl.checked_sub(&cr)
        .ok()
        .and_then(|diff| reduce(&diff))
        .is_some_and(|p| p.is_zero())
}

fn contains_i(expr: &Expr) -> bool {
    contains_i_depth(expr, 0)
}

fn contains_i_depth(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(|c| contains_i_depth(c, depth + 1))
}

fn to_frac(expr: &Expr, depth: usize) -> Option<Frac> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(v) => Some((MultiPoly::constant(v.clone()), MultiPoly::one())),
        Expr::Const(MathConst::I) => Some(var_frac(IMAG_ATOM)),
        Expr::Const(MathConst::Pi) => Some(var_frac("\u{1}pi")),
        Expr::Const(MathConst::E) => Some(var_frac("\u{1}e")),
        Expr::Const(MathConst::Infinity) => None,
        Expr::Symbol(s) => Some(var_frac(&format!("v:{s}"))),
        Expr::Add(items) => add_fracs(items, next),
        Expr::Mul(items) => mul_fracs(items, next),
        Expr::Pow(base, exp) => pow_frac(base, exp, next),
        Expr::Func(FuncKind::Sin, args) if args.len() == 1 => {
            let _ = to_frac(&args[0], next)?;
            Some(var_frac(&format!("\u{1}sin\u{1}{:?}", args[0])))
        }
        Expr::Func(FuncKind::Cos, args) if args.len() == 1 => {
            let _ = to_frac(&args[0], next)?;
            Some(var_frac(&format!("\u{1}cos\u{1}{:?}", args[0])))
        }
        _ => None,
    }
}

fn var_frac(name: &str) -> Frac {
    (MultiPoly::var(SymbolId::new(name)), MultiPoly::one())
}

fn add_fracs(items: &[Expr], depth: usize) -> Option<Frac> {
    let mut acc = (MultiPoly::zero(), MultiPoly::one());
    for item in items {
        let term = to_frac(item, depth)?;
        let n = acc
            .0
            .checked_mul(&term.1)
            .ok()?
            .checked_add(&term.0.checked_mul(&acc.1).ok()?)
            .ok()?;
        let d = acc.1.checked_mul(&term.1).ok()?;
        acc = (reduce(&n)?, reduce(&d)?);
    }
    Some(acc)
}

fn mul_fracs(items: &[Expr], depth: usize) -> Option<Frac> {
    let mut acc = (MultiPoly::one(), MultiPoly::one());
    for item in items {
        let term = to_frac(item, depth)?;
        let n = acc.0.checked_mul(&term.0).ok()?;
        let d = acc.1.checked_mul(&term.1).ok()?;
        acc = (reduce(&n)?, reduce(&d)?);
    }
    Some(acc)
}

fn pow_frac(base: &Expr, exp: &Expr, depth: usize) -> Option<Frac> {
    let k = exact_eval::as_int(exp)?.to_i64()?;
    let p = u32::try_from(k.unsigned_abs()).ok().filter(|&v| v <= 16)?;
    let (n, d) = to_frac(base, depth)?;
    if k <= 0 && reduce(&n)?.is_zero() {
        return None;
    }
    let np = reduce(&n.checked_pow(p).ok()?)?;
    let dp = reduce(&d.checked_pow(p).ok()?)?;
    if k < 0 {
        (!np.is_zero()).then_some((dp, np))
    } else {
        Some((np, dp))
    }
}

fn reduce(poly: &MultiPoly) -> Option<MultiPoly> {
    let mut total = MultiPoly::zero();
    for (mon, coeff) in poly.terms() {
        let mut term = MultiPoly::constant(coeff.clone());
        for (var, &exp) in mon {
            term = term.checked_mul(&reduce_factor(var, exp)?).ok()?;
            if term.terms().len() > MAX_TERMS {
                return None;
            }
        }
        total = total.checked_add(&term).ok()?;
        if total.terms().len() > MAX_TERMS {
            return None;
        }
    }
    Some(total)
}

fn reduce_factor(var: &SymbolId, exp: u32) -> Option<MultiPoly> {
    let name = var.as_str();
    if name == IMAG_ATOM {
        let sign = if (exp / 2).is_multiple_of(2) { 1 } else { -1 };
        let c = MultiPoly::constant(Rat::from_i64(sign));
        return if exp % 2 == 1 {
            c.checked_mul(&MultiPoly::var(var.clone())).ok()
        } else {
            Some(c)
        };
    }
    if let Some(rest) = name.strip_prefix("\u{1}sin\u{1}")
        && (2..=16).contains(&exp)
    {
        let cos_sym = SymbolId::new(format!("\u{1}cos\u{1}{rest}"));
        let one_minus_c2 = MultiPoly::one()
            .checked_sub(&MultiPoly::var(cos_sym).checked_pow(2).ok()?)
            .ok()?;
        let pairs = one_minus_c2.checked_pow(exp / 2).ok()?;
        return if exp % 2 == 1 {
            pairs.checked_mul(&MultiPoly::var(var.clone())).ok()
        } else {
            Some(pairs)
        };
    }
    let mut single = BTreeMap::new();
    let mut mon = Monomial::new();
    mon.insert(var.clone(), exp);
    single.insert(mon, Rat::one());
    MultiPoly::from_terms(single).ok()
}
