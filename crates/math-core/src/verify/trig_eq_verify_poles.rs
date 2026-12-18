//! Independent empty-set proofs for `tan(u) = ±tan(v)` and `cot(u) = ±cot(v)`
//! when every periodic solution candidate lies on a function pole.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

use super::exact_eval;

/// True when one side is `0` and the other is `c * u^(-k)` (`c != 0`, `k > 0`),
/// which can never vanish on its real domain.
pub(super) fn nonzero_reciprocal_eq_zero(left: &Expr, right: &Expr) -> bool {
    let is_zero = |e: &Expr| exact_eval::constant_rational(e).is_some_and(|v| v.is_zero());
    (is_zero(right) && is_nonzero_reciprocal(left, 0))
        || (is_zero(left) && is_nonzero_reciprocal(right, 0))
}

fn is_nonzero_reciprocal(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match expr {
        Expr::Pow(base, exp) => {
            !matches!(base.as_ref(), Expr::Const(MathConst::Infinity))
                && exact_eval::constant_rational(exp)
                    .is_some_and(|v| v.is_integer() && v.is_negative())
        }
        Expr::Mul(items) => {
            let mut has_recip = false;
            for item in items {
                if let Some(c) = exact_eval::constant_rational(item) {
                    if c.is_zero() {
                        return false;
                    }
                } else if is_nonzero_reciprocal(item, depth + 1) {
                    has_recip = true;
                } else {
                    return false;
                }
            }
            has_recip
        }
        _ => false,
    }
}

/// True when `left = right` is `±f(k1*x + b1*pi) = ±f(k2*x + b2*pi)` for
/// `f ∈ {tan, cot}` and every algebraic candidate hits a pole of `f`.
pub(super) fn tan_cot_pair_all_poles(left: &Expr, right: &Expr) -> bool {
    let (Some((s1, k1, u, r1)), Some((s2, k2, v, r2))) =
        (signed_tan_cot(left), signed_tan_cot(right))
    else {
        return false;
    };
    if k1 != k2 {
        return false;
    }
    let mut syms = u.free_symbols();
    syms.extend(v.free_symbols());
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    let (Some((a1, b1)), Some((mut a2, mut b2))) = (linear_pi_arg(u, &var), linear_pi_arg(v, &var))
    else {
        return false;
    };
    if s1 != s2 {
        a2 = a2.neg_val();
        b2 = b2.neg_val();
    }
    all_residues_poles(k1, r1 || r2, &a1, &b1, &a2, &b2).unwrap_or(false)
}

fn all_residues_poles(
    kind: FuncKind,
    has_recip: bool,
    a1: &Rat,
    b1: &Rat,
    a2: &Rat,
    b2: &Rat,
) -> Option<bool> {
    let slope = a1.checked_sub(a2).ok()?;
    let rhs_pi = b2.checked_sub(b1).ok()?;
    if slope.is_zero() {
        return Some(!rhs_pi.is_integer());
    }
    let base_pi = rhs_pi.checked_div(&slope).ok()?;
    let period_pi = Rat::one().checked_div(&slope.abs()).ok()?;
    let u0 = a1.checked_mul(&base_pi).ok()?.checked_add(b1).ok()?;
    let step = a1.checked_mul(&period_pi).ok()?;
    let q = step.denom().to_i64()?;
    if !(1..=16).contains(&q) {
        return Some(false);
    }
    let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
    Some((0..q).all(|r| {
        let Ok(angle) = step
            .checked_mul(&Rat::from_i64(r))
            .and_then(|shift| u0.checked_add(&shift))
        else {
            return false;
        };
        let is_half = angle.checked_sub(&half).is_ok_and(|v| v.is_integer());
        let is_int = angle.is_integer();
        if has_recip {
            is_half || is_int
        } else if kind == FuncKind::Tan {
            is_half
        } else {
            is_int
        }
    }))
}

fn tan_cot_atom(expr: &Expr) -> Option<(FuncKind, &Expr, bool)> {
    if let Expr::Func(kind @ (FuncKind::Tan | FuncKind::Cot), args) = expr
        && let [arg] = args.as_slice()
    {
        return Some((*kind, arg, false));
    }
    if let Expr::Pow(base, exp) = expr
        && exact_eval::constant_rational(exp).is_some_and(|v| v.neg_val().is_one())
        && let Expr::Func(kind @ (FuncKind::Tan | FuncKind::Cot), args) = base.as_ref()
        && let [arg] = args.as_slice()
    {
        let flipped = if *kind == FuncKind::Tan {
            FuncKind::Cot
        } else {
            FuncKind::Tan
        };
        return Some((flipped, arg, true));
    }
    None
}

fn signed_tan_cot(expr: &Expr) -> Option<(bool, FuncKind, &Expr, bool)> {
    if let Some((kind, arg, recip)) = tan_cot_atom(expr) {
        return Some((true, kind, arg, recip));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut sign = true;
    let mut found = None;
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            if r.is_one() {
                continue;
            }
            if r.neg_val().is_one() {
                sign = !sign;
                continue;
            }
            return None;
        }
        if found.is_some() {
            return None;
        }
        found = Some(tan_cot_atom(item)?);
    }
    let (kind, arg, recip) = found?;
    Some((sign, kind, arg, recip))
}

/// Extracts `(a, b)` from `a*var + b*pi` with rational `a, b`.
pub(super) fn linear_pi_arg(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut a, mut b) = (Rat::zero(), Rat::zero());
    for term in terms {
        if let Some(coeff) = var_coeff(term, var) {
            a = a.checked_add(&coeff).ok()?;
        } else if let Some(coeff) = pi_coeff(term) {
            b = b.checked_add(&coeff).ok()?;
        } else if exact_eval::constant_rational(term).is_some_and(|r| r.is_zero()) {
            continue;
        } else {
            return None;
        }
    }
    Some((a, b))
}

fn var_coeff(term: &Expr, var: &SymbolId) -> Option<Rat> {
    if matches!(term, Expr::Symbol(name) if name == var) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut saw_var = false;
    for item in items {
        if matches!(item, Expr::Symbol(name) if name == var) && !saw_var {
            saw_var = true;
        } else {
            let r = exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    saw_var.then_some(coeff)
}

fn pi_coeff(term: &Expr) -> Option<Rat> {
    if matches!(term, Expr::Const(MathConst::Pi)) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut saw_pi = false;
    for item in items {
        if matches!(item, Expr::Const(MathConst::Pi)) && !saw_pi {
            saw_pi = true;
        } else {
            let r = exact_eval::constant_rational(item)?;
            coeff = coeff.checked_mul(&r).ok()?;
        }
    }
    saw_pi.then_some(coeff)
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    fn walk<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
        match expr {
            Expr::Add(items) if depth < 64 => {
                items.iter().for_each(|item| walk(item, out, depth + 1));
            }
            other => out.push(other),
        }
    }
    walk(expr, out, 0);
}
