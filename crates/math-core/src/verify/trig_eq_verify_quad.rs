//! Independent TCB emptiness certification (`NoSolution`) for quadratic-in-trig
//! inequalities, including `cos(2u)` and mixed Pythagorean `sin^2`/`cos^2` reductions.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp};
use crate::num::Rat;

use super::{eval, exact_eval};

/// Independently proves that a quadratic-in-`sin`/`cos`/`tan` inequality (including
/// `cos(2u)` and mixed `sin^2`/`cos^2` reductions) has no real solutions using exact
/// rational extrema on `[-1, 1]` (or discriminant on `R` for `tan`).
pub(super) fn quad_trig_ineq_empty(op: RelOp, left: &Expr, right: &Expr) -> bool {
    let Some((func, a, p, q, eff_op)) = parse_quad_trig_verify(op, left, right) else {
        return false;
    };
    if func == FuncKind::Tan {
        let Ok(four_aq) = Rat::from_i64(4)
            .checked_mul(&a)
            .and_then(|v| v.checked_mul(&q))
        else {
            return false;
        };
        let Ok(disc) = p.checked_mul(&p).and_then(|p2| p2.checked_sub(&four_aq)) else {
            return false;
        };
        return match eff_op {
            RelOp::Lt => !disc.is_positive(),
            RelOp::Le => disc.is_negative(),
            _ => false,
        };
    }
    let eval_q = |t: &Rat| -> Option<Rat> {
        a.checked_mul(t)
            .ok()?
            .checked_mul(t)
            .ok()?
            .checked_add(&p.checked_mul(t).ok()?)
            .ok()?
            .checked_add(&q)
            .ok()
    };
    let (one, neg_one) = (Rat::one(), Rat::from_i64(-1));
    let Ok(two_a) = a.checked_mul(&Rat::from_i64(2)) else {
        return false;
    };
    let Ok(vertex) = p.neg_val().checked_div(&two_a) else {
        return false;
    };
    let t_min = vertex.clamp(neg_one.clone(), one.clone());
    let (Some(q_min), Some(q_neg), Some(q_pos)) = (eval_q(&t_min), eval_q(&neg_one), eval_q(&one))
    else {
        return false;
    };
    let q_max = if q_neg > q_pos { q_neg } else { q_pos };
    match eff_op {
        RelOp::Lt => !q_min.is_negative(),
        RelOp::Le => q_min.is_positive(),
        RelOp::Gt => !q_max.is_positive(),
        RelOp::Ge => q_max.is_negative(),
        _ => false,
    }
}

struct QuadVerifyAccum {
    sin_sq: Rat,
    cos_sq: Rat,
    tan_sq: Rat,
    sin_lin: Rat,
    cos_lin: Rat,
    tan_lin: Rat,
    cos_2u: Rat,
    constant: Rat,
}

impl QuadVerifyAccum {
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
        }
    }
}

fn parse_quad_trig_verify(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(FuncKind, Rat, Rat, Rat, RelOp)> {
    let mut terms = Vec::new();
    flatten_add_signed(left, 1, &mut terms, 0);
    flatten_add_signed(right, -1, &mut terms, 0);
    let mut parsed = Vec::new();
    let mut acc = QuadVerifyAccum::new();
    for (sign, term) in terms {
        if term.free_symbols().is_empty() {
            let r = exact_eval::constant_rational(term)?;
            let sr = if sign < 0 { r.neg_val() } else { r };
            acc.constant = acc.constant.checked_add(&sr).ok()?;
            continue;
        }
        let (c, k, u, deg) = parse_trig_term_verify(term)?;
        let sc = if sign < 0 { c.neg_val() } else { c };
        parsed.push((sc, k, u, deg));
    }
    let (base_arg, dbl_arg) = resolve_verify_args(&parsed)?;
    for (sc, k, u, deg) in parsed {
        if dbl_arg
            .as_ref()
            .is_some_and(|d| eval::eval_diff_is_zero(d, &u))
            && k == FuncKind::Cos
            && deg == 1
        {
            acc.cos_2u = acc.cos_2u.checked_add(&sc).ok()?;
            continue;
        }
        if !eval::eval_diff_is_zero(&u, &base_arg) {
            return None;
        }
        match (k, deg) {
            (FuncKind::Sin, 2) => acc.sin_sq = acc.sin_sq.checked_add(&sc).ok()?,
            (FuncKind::Cos, 2) => acc.cos_sq = acc.cos_sq.checked_add(&sc).ok()?,
            (FuncKind::Tan, 2) => acc.tan_sq = acc.tan_sq.checked_add(&sc).ok()?,
            (FuncKind::Sin, 1) => acc.sin_lin = acc.sin_lin.checked_add(&sc).ok()?,
            (FuncKind::Cos, 1) => acc.cos_lin = acc.cos_lin.checked_add(&sc).ok()?,
            (FuncKind::Tan, 1) => acc.tan_lin = acc.tan_lin.checked_add(&sc).ok()?,
            _ => return None,
        }
    }
    finalize_quad_verify(acc, op)
}

fn resolve_verify_args(parsed: &[(Rat, FuncKind, Expr, u8)]) -> Option<(Expr, Option<Expr>)> {
    let mut unique: Vec<Expr> = Vec::new();
    for (_, _, arg, _) in parsed {
        if !unique.iter().any(|u| eval::eval_diff_is_zero(u, arg)) {
            unique.push(arg.clone());
            if unique.len() > 2 {
                return None;
            }
        }
    }
    match unique.as_slice() {
        [single] => Some((single.clone(), None)),
        [a, b] => {
            if is_double_arg_verify(a, b) {
                Some((a.clone(), Some(b.clone())))
            } else if is_double_arg_verify(b, a) {
                Some((b.clone(), Some(a.clone())))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_double_arg_verify(base: &Expr, cand: &Expr) -> bool {
    eval::eval_diff_is_zero(&Expr::mul(vec![Expr::int(2), base.clone()]), cand)
}

fn finalize_quad_verify(
    acc: QuadVerifyAccum,
    op: RelOp,
) -> Option<(FuncKind, Rat, Rat, Rat, RelOp)> {
    let has_tan = !acc.tan_sq.is_zero() || !acc.tan_lin.is_zero();
    let has_sc = !acc.sin_sq.is_zero()
        || !acc.cos_sq.is_zero()
        || !acc.sin_lin.is_zero()
        || !acc.cos_lin.is_zero()
        || !acc.cos_2u.is_zero();
    if has_tan && has_sc {
        return None;
    }
    let two = Rat::from_i64(2);
    let (func, a, p, q) = if has_tan {
        (FuncKind::Tan, acc.tan_sq, acc.tan_lin, acc.constant)
    } else if !acc.sin_lin.is_zero() && acc.cos_lin.is_zero() {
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
    } else if acc.sin_lin.is_zero() {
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
        Some((func, a.neg_val(), p.neg_val(), q.neg_val(), flip_rel(op)))
    } else {
        Some((func, a, p, q, op))
    }
}

fn flip_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

fn flatten_add_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>, depth: usize) {
    if depth > 32 {
        out.push((sign, expr));
        return;
    }
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                flatten_add_signed(x, sign, out, depth + 1);
            }
        }
        other => out.push((sign, other)),
    }
}

fn parse_trig_term_verify(expr: &Expr) -> Option<(Rat, FuncKind, Expr, u8)> {
    let mut factors = Vec::new();
    flatten_mul_verify(expr, &mut factors, 0);
    let mut coeff = Rat::one();
    let mut found = None;
    for f in factors {
        if f.free_symbols().is_empty() {
            coeff = coeff.checked_mul(&exact_eval::constant_rational(f)?).ok()?;
        } else if found.is_none() {
            found = match f {
                Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), args)
                    if args.len() == 1 =>
                {
                    Some((*k, args[0].clone(), 1u8))
                }
                Expr::Pow(base, exp) if **exp == Expr::int(2) => match base.as_ref() {
                    Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), args)
                        if args.len() == 1 =>
                    {
                        Some((*k, args[0].clone(), 2u8))
                    }
                    _ => None,
                },
                _ => None,
            };
            found.as_ref()?;
        } else {
            return None;
        }
    }
    let (k, u, d) = found?;
    Some((coeff, k, u, d))
}

fn flatten_mul_verify<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) {
    if depth > 32 {
        out.push(expr);
        return;
    }
    match expr {
        Expr::Mul(xs) => {
            for x in xs {
                flatten_mul_verify(x, out, depth + 1);
            }
        }
        other => out.push(other),
    }
}
