//! Independent TCB verification for nested log inequalities with root endpoints.
#![forbid(unsafe_code)]

use crate::ast::{Bound, Expr, FuncKind, MathConst, RelOp, SymbolId, VerifyFailure};
use crate::num::Rat;

use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, scale_vec, vec_to_const_rat,
};
use super::obligations::VerificationContext;

fn log_base_arg(e: &Expr) -> Option<(&Expr, Expr)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((&a[0], a[1].clone())),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((&a[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => Some((&a[0], Expr::Const(MathConst::E))),
        _ => None,
    }
}

/// A constant level has exactly one inverse under a chain of logarithms.
/// The other endpoint is the limit on the requested side of that level.
/// Reconstruct both from the original argument list. No evaluation at a
/// floating-point test point can distinguish all the possible narrow cells.
pub(super) fn check_nested(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
) -> Option<Option<VerifyFailure>> {
    use super::domain_check;
    use crate::ast::Answer;
    let Expr::Rel(op, left, right) = ctx.original_problem else {
        return None;
    };
    let (op, expr, c) = match (eval_const_exp_rat(left, 0), eval_const_exp_rat(right, 0)) {
        (None, Some(c)) => (*op, left, c),
        (Some(c), None) => (op.converse(), right, c),
        _ => return None,
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let var = super::obligations::target_symbol(ctx, ctx.original_problem)?;
    let bases = log_chain(expr, &var)?;
    let (inner, outer) = bases.split_last()?;
    let level = outer.iter().try_fold(c, rational_image)?;
    // Single logarithms have a separate proof for affine arguments and arbitrary powers.
    if outer.is_empty() && !matches!(level.denom().to_i64(), Some(2..=6)) {
        return None;
    }
    let upper = matches!(op, RelOp::Lt | RelOp::Le);
    let backwards = bases.iter().filter(|b| **b < Rat::one()).count() % 2 == 1;
    let closed = matches!(op, RelOp::Le | RelOp::Ge);
    let limit = limit_before_inner(outer, upper)?;
    let valid = match ctx.answer {
        Some(Answer::IntervalSet { var: x, intervals }) if x == &var && intervals.len() == 1 => {
            let item = &intervals[0];
            let (at, edge) = if upper != backwards {
                (item.upper(), item.lower())
            } else {
                (item.lower(), item.upper())
            };
            at.is_inclusive() == closed
                && !edge.is_inclusive()
                && is_power(at, inner, &level)
                && limit.matches(edge, inner)
        }
        _ => false,
    };
    let ok = valid
        && step.before == step.after
        && domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
        && domain_check::check_domain(ctx.active_domain, ctx.original_problem, &Expr::int(0))
            .is_ok();
    Some((!ok).then_some(VerifyFailure::IntervalSignMismatch))
}

fn log_chain(mut e: &Expr, var: &SymbolId) -> Option<Vec<Rat>> {
    let mut bases = Vec::new();
    while let Some((arg, base)) = log_base_arg(e) {
        let b = eval_const_exp_rat(&base, 0)?;
        if bases.len() >= 6 || !b.is_positive() || b.is_one() {
            return None;
        }
        bases.push(b);
        e = arg;
    }
    matches!(e, Expr::Symbol(x) if x == var).then_some(bases)
}

fn rational_image(level: Rat, b: &Rat) -> Option<Rat> {
    if level.is_integer() {
        return b
            .checked_pow(i32::try_from(level.numer().to_i64()?).ok()?)
            .ok();
    }
    let prime = const_base_primes(&rat_expr(b))?;
    vec_to_const_rat(&scale_vec(&prime, &level)?)
}

/// There is at most one transition from an infinite limit to a finite one.
/// It occurs at the first layer where b^t tends to zero.
enum Limit {
    Infinite(bool),
    Finite(Rat),
}

fn limit_before_inner(outer: &[Rat], lower: bool) -> Option<Limit> {
    let mut positive = !lower;
    for (i, b) in outer.iter().enumerate() {
        if positive != (*b > Rat::one()) {
            let y = outer[i + 1..]
                .iter()
                .try_fold(Rat::zero(), rational_image)?;
            return Some(Limit::Finite(y));
        }
        positive = true;
    }
    Some(Limit::Infinite(positive))
}

impl Limit {
    fn matches(&self, bound: &Bound, b: &Rat) -> bool {
        match self {
            Self::Finite(t) => is_power(bound, b, t),
            Self::Infinite(positive) if *positive == (*b > Rat::one()) => {
                bound == &Bound::pos_inf()
            }
            Self::Infinite(_) => bound == &Bound::open(Expr::int(0)),
        }
    }
}

fn is_power(bound: &Bound, b: &Rat, t: &Rat) -> bool {
    let crate::ast::Endpoint::Finite(value) = bound.endpoint() else {
        return false;
    };
    if !value.free_symbols().is_empty() {
        return false;
    }
    if let Expr::Pow(base, exp) = value {
        return eval_const_exp_rat(base, 0).as_ref() == Some(b)
            && eval_const_exp_rat(exp, 0).as_ref() == Some(t);
    }
    let Some(p) = t.numer().to_i64().and_then(|n| i32::try_from(n).ok()) else {
        return false;
    };
    let Some(q @ 1..=6) = t.denom().to_i64() else {
        return false;
    };
    let Ok(target) = b.checked_pow(p) else {
        return false;
    };
    let (degree, radicand) = match value {
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let Expr::Int(d) = &a[0] else {
                return false;
            };
            let Some(d @ 2..=6) = d.to_i64() else {
                return false;
            };
            (d, &a[1])
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (2, &a[0]),
        _ => (1, value),
    };
    let Some(r) = eval_const_exp_rat(radicand, 0) else {
        return false;
    };
    r.is_positive()
        && (if q == degree {
            r == target
        } else {
            matches!(
                (r.checked_pow(q as i32), target.checked_pow(degree as i32)),
                (Ok(a), Ok(b)) if a == b
            )
        })
}
