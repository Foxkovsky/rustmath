//! Exact reductions for closed angles and inverse identities.

use core::cmp::Ordering;

use super::{
    eval,
    exact_eval::{self, constant_expr_value},
    trig_equiv_angles,
};
use crate::ast::{Expr, FuncKind, MathConst};
use crate::num::Rat;

/// Keep poles and unrecognized angles opaque.
pub(crate) fn reduction(kind: FuncKind, args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Some(inv) = trig_of_inverse_reduction(kind, argument) {
        return Some(inv);
    }
    if matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    ) && plain_angle(argument)
    {
        return circular_value(kind, argument);
    }
    let value = constant_expr_value(argument)?;
    let zero = value.is_zero();
    match kind {
        FuncKind::Sin
        | FuncKind::Tan
        | FuncKind::Sinh
        | FuncKind::Tanh
        | FuncKind::Asin
        | FuncKind::Atan => zero.then(|| Expr::int(0)),
        FuncKind::Cos | FuncKind::Cosh => zero.then(|| Expr::int(1)),
        FuncKind::Sign => value.sign_real().ok().map(|ord| {
            Expr::int(match ord {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            })
        }),
        _ => None,
    }
}

fn trig_of_inverse_reduction(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    let Expr::Func(inner, inner_args) = argument else {
        return None;
    };
    let [u] = inner_args.as_slice() else {
        return None;
    };
    let val = constant_expr_value(u)?;
    let one = crate::canon::surd::QuadSurd::from_rat(&crate::num::Rat::one());
    let abs_sq = val.checked_mul(&val).ok()?;
    let ge_one = abs_sq.cmp_real(&one).ok()? != Ordering::Less;
    let le_one = abs_sq.cmp_real(&one).ok()? != Ordering::Greater;
    match (kind, inner) {
        (FuncKind::Cos, FuncKind::Asec) | (FuncKind::Sin, FuncKind::Acsc) if ge_one => {
            Some(one.checked_div(&val).ok()?.to_expr())
        }
        (FuncKind::Cos, FuncKind::Acos) | (FuncKind::Sin, FuncKind::Asin) if le_one => {
            Some(val.to_expr())
        }
        (FuncKind::Tan, FuncKind::Atan) | (FuncKind::Cot, FuncKind::Acot) => Some(val.to_expr()),
        _ => None,
    }
}

// Restrict recursive coefficient recognition to arithmetic. Nested trig
// expressions otherwise feed back into evaluation during angle recognition.
fn plain_angle(e: &Expr) -> bool {
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi) => true,
        Expr::Mul(_) | Expr::Add(_) | Expr::Pow(..) => !e.any_child(|v| !plain_angle(v)),
        _ => false,
    }
}

pub(super) fn circular_value(k: FuncKind, angle: &Expr) -> Option<Expr> {
    match k {
        FuncKind::Sin | FuncKind::Cos => trig_equiv_angles::special_value(k, angle),
        FuncKind::Tan => ratio_const(
            trig_equiv_angles::special_value(FuncKind::Sin, angle)?,
            trig_equiv_angles::special_value(FuncKind::Cos, angle)?,
        ),
        FuncKind::Cot => ratio_const(
            trig_equiv_angles::special_value(FuncKind::Cos, angle)?,
            trig_equiv_angles::special_value(FuncKind::Sin, angle)?,
        ),
        FuncKind::Sec => ratio_const(
            Expr::int(1),
            trig_equiv_angles::special_value(FuncKind::Cos, angle)?,
        ),
        FuncKind::Csc => ratio_const(
            Expr::int(1),
            trig_equiv_angles::special_value(FuncKind::Sin, angle)?,
        ),
        _ => None,
    }
}

fn ratio_const(num: Expr, den: Expr) -> Option<Expr> {
    if eval::constant_value(&den).is_some_and(|v| v.is_zero()) {
        return None;
    }
    if let (Some(nv), Some(dv)) = (eval::constant_value(&num), eval::constant_value(&den))
        && let Ok(q) = nv.checked_div(&dv)
    {
        return Some(q.to_expr());
    }
    Some(Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]))
}

/// Write a closed arithmetic expression as a+bπ over Q. Multiplication
/// visits every factor even after an exact zero, retaining all original
/// denominator and pole checks. A surviving π² term is unsupported.
pub(crate) fn as_pi_linear(expr: &Expr) -> Option<(Rat, Rat)> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    split_angle(expr)
}

pub(crate) fn pi_multiple(expr: &Expr) -> Option<Rat> {
    let (a, b) = as_pi_linear(expr)?;
    a.is_zero().then_some(b)
}

fn split_angle(expr: &Expr) -> Option<(Rat, Rat)> {
    match expr {
        Expr::Const(MathConst::Pi) => Some((Rat::zero(), Rat::one())),
        Expr::Add(xs) => xs.iter().try_fold((Rat::zero(), Rat::zero()), |(a, b), x| {
            let (xa, xb) = split_angle(x)?;
            Some((a.checked_add(&xa).ok()?, b.checked_add(&xb).ok()?))
        }),
        Expr::Mul(xs) => xs.iter().try_fold((Rat::one(), Rat::zero()), |(a, b), x| {
            let (xa, xb) = split_angle(x)?;
            if !b.is_zero() && !xb.is_zero() {
                return None;
            }
            let c0 = a.checked_mul(&xa).ok()?;
            let c1 = a
                .checked_mul(&xb)
                .ok()?
                .checked_add(&b.checked_mul(&xa).ok()?)
                .ok()?;
            Some((c0, c1))
        }),
        _ => Some((exact_eval::constant_rational(expr)?, Rat::zero())),
    }
}

#[cfg(test)]
mod tests {
    use super::{Expr, FuncKind, MathConst, Rat, pi_multiple};

    #[test]
    fn zero_does_not_hide_an_undefined_angle_factor() {
        let pi = Expr::Const(MathConst::Pi);
        let x = Expr::int(0);
        let zero = Expr::add(vec![pi.clone(), Expr::mul(vec![Expr::int(-1), pi.clone()])]);
        assert_eq!(pi_multiple(&zero), Some(Rat::zero()));
        let half = Expr::mul(vec![Expr::rat(1, 2), pi.clone()]);
        for bad in [
            Expr::pow(x.clone(), Expr::int(-1)),
            Expr::func(FuncKind::Tan, vec![half]),
            Expr::func(FuncKind::Sqrt, vec![Expr::int(-1)]),
        ] {
            let mut terms = vec![x.clone(), pi.clone(), bad];
            for _ in 0..terms.len() {
                terms.rotate_left(1);
                assert!(pi_multiple(&Expr::Mul(terms.clone())).is_none());
            }
        }
        assert!(pi_multiple(&Expr::add(vec![pi.clone(), Expr::int(1)])).is_none());
        assert!(pi_multiple(&Expr::mul(vec![pi.clone(), pi])).is_none());
    }
}
