//! Quadratic-in-trig and double-angle reducible trigonometric inequalities:
//! `a*f(u)^2 + p*f(u) + q <op> 0` (`f in {sin, cos, tan}`), plus `cos(2u)` and
//! mixed Pythagorean `sin^2`/`cos^2` reductions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::m3_trig_ineq::{TrigIneqMode, flatten_add_signed, flip};
pub(super) use super::m3_trig_ineq_quad_solve::solve_quad_trig;

struct QuadAccum {
    sin_sq: Rat,
    cos_sq: Rat,
    tan_sq: Rat,
    sin_lin: Rat,
    cos_lin: Rat,
    tan_lin: Rat,
    cos_2u: Rat,
    constant: Rat,
    arg: Option<Expr>,
    cos_2u_arg: Option<Expr>,
}

impl QuadAccum {
    fn new() -> Self {
        Self {
            sin_sq: Rat::zero(),
            cos_sq: Rat::zero(),
            tan_sq: Rat::zero(),
            sin_lin: Rat::zero(),
            cos_lin: Rat::zero(),
            tan_lin: Rat::zero(),
            cos_2u: Rat::zero(),
            constant: Rat::zero(),
            arg: None,
            cos_2u_arg: None,
        }
    }
}

/// Recognizes quadratic-in-`sin`/`cos`/`tan` or `cos(2u)`-reducible inequalities.
pub(super) fn extract_quad_trig(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Expr, Rat, Rat, Rat, RelOp)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms);
    flatten_add_signed(right, -1, &mut terms);
    let mut parsed = Vec::new();
    let mut acc = QuadAccum::new();
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let r = as_rat(&canon(term).ok()?)?;
            acc.constant = acc.constant.checked_add(&signed_rat(r, sign)).ok()?;
            continue;
        }
        let (coeff, kind, arg, power) = parse_trig_power(term)?;
        parsed.push((signed_rat(coeff, sign), kind, arg, power));
    }
    let (base_arg, dbl_arg) = resolve_trig_args(&parsed)?;
    acc.arg = Some(base_arg.clone());
    acc.cos_2u_arg = dbl_arg.clone();
    for (ec, kind, arg, power) in parsed {
        if dbl_arg.as_ref() == Some(&arg) && kind == FuncKind::Cos && power == 1 {
            acc.cos_2u = acc.cos_2u.checked_add(&ec).ok()?;
            continue;
        }
        if arg != base_arg {
            return None;
        }
        match (kind, power) {
            (FuncKind::Sin, 2) => acc.sin_sq = acc.sin_sq.checked_add(&ec).ok()?,
            (FuncKind::Cos, 2) => acc.cos_sq = acc.cos_sq.checked_add(&ec).ok()?,
            (FuncKind::Tan, 2) => acc.tan_sq = acc.tan_sq.checked_add(&ec).ok()?,
            (FuncKind::Sin, 1) => acc.sin_lin = acc.sin_lin.checked_add(&ec).ok()?,
            (FuncKind::Cos, 1) => acc.cos_lin = acc.cos_lin.checked_add(&ec).ok()?,
            (FuncKind::Tan, 1) => acc.tan_lin = acc.tan_lin.checked_add(&ec).ok()?,
            _ => return None,
        }
    }
    finalize_quad(acc, op)
}

fn resolve_trig_args(parsed: &[(Rat, FuncKind, Expr, u8)]) -> Option<(Expr, Option<Expr>)> {
    let mut unique: Vec<Expr> = Vec::new();
    for (_, _, arg, _) in parsed {
        if !unique.contains(arg) {
            unique.push(arg.clone());
            if unique.len() > 2 {
                return None;
            }
        }
    }
    match unique.as_slice() {
        [single] => Some((single.clone(), None)),
        [a, b] => {
            if is_double_arg(a, b) {
                Some((a.clone(), Some(b.clone())))
            } else if is_double_arg(b, a) {
                Some((b.clone(), Some(a.clone())))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn finalize_quad(acc: QuadAccum, op: RelOp) -> Option<(FuncKind, Expr, Rat, Rat, Rat, RelOp)> {
    let arg = acc.arg?;
    if let Some(c2_arg) = &acc.cos_2u_arg
        && !is_double_arg(&arg, c2_arg)
    {
        return None;
    }
    let has_tan = !acc.tan_sq.is_zero() || !acc.tan_lin.is_zero();
    let has_sc = !acc.sin_sq.is_zero()
        || !acc.cos_sq.is_zero()
        || !acc.sin_lin.is_zero()
        || !acc.cos_lin.is_zero()
        || !acc.cos_2u.is_zero();
    if has_tan && has_sc {
        return None;
    }
    let (func, a, p, q) = if has_tan {
        (FuncKind::Tan, acc.tan_sq, acc.tan_lin, acc.constant)
    } else if !acc.sin_lin.is_zero() && acc.cos_lin.is_zero() {
        let two = Rat::from_i64(2);
        let a = acc
            .sin_sq
            .checked_sub(&acc.cos_sq)
            .ok()?
            .checked_sub(&acc.cos_2u.checked_mul(&two).ok()?)
            .ok()?;
        let q = acc
            .constant
            .checked_add(&acc.cos_sq)
            .ok()?
            .checked_add(&acc.cos_2u)
            .ok()?;
        (FuncKind::Sin, a, acc.sin_lin, q)
    } else if !acc.cos_lin.is_zero() && acc.sin_lin.is_zero() {
        let two = Rat::from_i64(2);
        let a = acc
            .cos_sq
            .checked_sub(&acc.sin_sq)
            .ok()?
            .checked_add(&acc.cos_2u.checked_mul(&two).ok()?)
            .ok()?;
        let q = acc
            .constant
            .checked_add(&acc.sin_sq)
            .ok()?
            .checked_sub(&acc.cos_2u)
            .ok()?;
        (FuncKind::Cos, a, acc.cos_lin, q)
    } else {
        return None;
    };
    if a.is_zero() {
        return None;
    }
    if a.is_negative() {
        Some((func, arg, a.neg_val(), p.neg_val(), q.neg_val(), flip(op)))
    } else {
        Some((func, arg, a, p, q, op))
    }
}

fn signed_rat(r: Rat, sign: i8) -> Rat {
    if sign < 0 { r.neg_val() } else { r }
}

fn is_double_arg(base: &Expr, cand: &Expr) -> bool {
    canon(&Expr::mul(vec![Expr::int(2), base.clone()]))
        .ok()
        .is_some_and(|d| d == *cand)
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth > 32 {
        out.push(expr);
        return;
    }
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul(item, out, depth + 1);
            }
        }
        other => out.push(other),
    }
}

fn parse_trig_power(expr: &Expr) -> Option<(Rat, FuncKind, Expr, u8)> {
    if let Some((k, a, p)) = bare_trig_power(expr) {
        return Some((Rat::one(), k, a, p));
    }
    if !matches!(expr, Expr::Mul(_)) {
        return None;
    }
    let mut items = Vec::new();
    flatten_mul(expr, &mut items, 0);
    let mut coeff = Rat::one();
    let mut found = None;
    for item in items {
        if item.free_symbols().is_empty() {
            coeff = coeff.checked_mul(&as_rat(&canon(item).ok()?)?).ok()?;
        } else if found.is_none() {
            found = bare_trig_power(item);
            found.as_ref()?;
        } else {
            return None;
        }
    }
    let (k, a, p) = found?;
    Some((coeff, k, a, p))
}

fn bare_trig_power(expr: &Expr) -> Option<(FuncKind, Expr, u8)> {
    match expr {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), args)
            if args.len() == 1 =>
        {
            Some((*k, args[0].clone(), 1))
        }
        Expr::Pow(base, exp) if **exp == Expr::int(2) => {
            let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), args) =
                base.as_ref()
            else {
                return None;
            };
            let [arg] = args.as_slice() else {
                return None;
            };
            Some((*k, arg.clone(), 2))
        }
        _ => None,
    }
}

/// Ensures `TrigIneqMode::Quadratic` is referenced cleanly.
pub(super) const QUAD_MODE: TrigIneqMode = TrigIneqMode::Quadratic;
