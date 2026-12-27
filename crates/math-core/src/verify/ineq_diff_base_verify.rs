//! Independent TCB verification for different-base exponential inequalities,
//! two-base log linear inequalities, and nested log inequalities with root endpoints.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Bound, Constraint, Expr, FuncKind, Interval, MathConst, RelOp, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exact_log_sum_sign;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, scale_vec, vec_to_const_rat,
};
use super::ineq_varbase_verify::intervals_match;
use super::obligations::VerificationContext;

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

pub(super) fn check_diff_base(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    if let Some(expected) = expected_exp_diff_base(op, left, right, var) {
        let ok = expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    if let Some(expected) = expected_two_base_log_x(op, left, right, var) {
        let ok = has_pos(ctx, &Expr::Symbol(var.clone()))
            && expected.len() == claimed.len()
            && expected
                .iter()
                .zip(claimed)
                .all(|(e, g)| intervals_match(e, g));
        return Some((!ok).then_some(VerifyFailure::IntervalSignMismatch));
    }
    None
}

pub(super) fn check_diff_base_no_solution(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    expected_exp_diff_base(op, left, right, var).is_some_and(|iv| iv.is_empty())
}

fn has_pos(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(e) => {
            super::eval::equivalent(e, target) || super::chain_equiv::chain_equiv(e, target)
        }
        _ => false,
    })
}

fn split_base_exp(expr: &Expr, var: &SymbolId) -> Option<(Rat, UniPoly)> {
    if !expr.free_symbols().contains(var) {
        let r = eval_const_exp_rat(expr, 0)?;
        return r
            .is_positive()
            .then(|| UniPoly::from_coeffs(vec![Rat::one()]).ok())
            .flatten()
            .map(|p| (r, p));
    }
    let Expr::Pow(b, e) = expr else { return None };
    let r = eval_const_exp_rat(b, 0)?;
    if !r.is_positive() {
        return None;
    }
    let p = UniPoly::from_expr(e, var).ok()??;
    (p.degree().unwrap_or(0) <= 2).then_some((r, p))
}

fn ln_combo(c1: &Rat, b1: &Rat, c2: &Rat, b2: &Rat) -> Expr {
    let mut terms = Vec::new();
    if !c1.is_zero() && !b1.is_one() {
        terms.push(Expr::mul(vec![
            rat_expr(c1),
            Expr::func(FuncKind::Ln, vec![rat_expr(b1)]),
        ]));
    }
    if !c2.is_zero() && !b2.is_one() {
        terms.push(Expr::mul(vec![
            rat_expr(&c2.neg_val()),
            Expr::func(FuncKind::Ln, vec![rat_expr(b2)]),
        ]));
    }
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

fn expected_exp_diff_base(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (b1, p) = split_base_exp(left, var)?;
    let (b2, q) = split_base_exp(right, var)?;
    if p.degree().unwrap_or(0) == 0 && q.degree().unwrap_or(0) == 0 {
        return None;
    }
    let c2 = ln_combo(&p.coeff(2), &b1, &q.coeff(2), &b2);
    let c1 = ln_combo(&p.coeff(1), &b1, &q.coeff(1), &b2);
    let c0 = ln_combo(&p.coeff(0), &b1, &q.coeff(0), &b2);
    let (s2, s1, s0) = (
        exact_log_sum_sign(&c2)?,
        exact_log_sum_sign(&c1)?,
        exact_log_sum_sign(&c0)?,
    );
    let closed = matches!(op, RelOp::Le | RelOp::Ge);
    let want_gt = matches!(op, RelOp::Gt | RelOp::Ge);
    if s2 == Ordering::Equal && s1 != Ordering::Equal {
        let root = Expr::mul(vec![Expr::int(-1), c0, Expr::pow(c1, Expr::int(-1))]);
        let bnd = if closed {
            Bound::closed(root)
        } else {
            Bound::open(root)
        };
        let iv = if want_gt == (s1 == Ordering::Greater) {
            Interval::new(bnd, Bound::pos_inf()).ok()?
        } else {
            Interval::new(Bound::neg_inf(), bnd).ok()?
        };
        return Some(vec![iv]);
    }
    if s2 != Ordering::Equal && s1 == Ordering::Equal {
        return pure_quad_expected(s2, s0, c2, c0, want_gt, closed);
    }
    None
}

fn pure_quad_expected(
    s2: Ordering,
    s0: Ordering,
    c2: Expr,
    c0: Expr,
    want_gt: bool,
    closed: bool,
) -> Option<Vec<Interval>> {
    let outside = want_gt == (s2 == Ordering::Greater);
    if s2 == s0 {
        return Some(if outside {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        });
    }
    if s0 == Ordering::Equal {
        return Some(match (outside, closed) {
            (true, true) => vec![Interval::all_reals()],
            (true, false) => vec![
                Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).ok()?,
                Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).ok()?,
            ],
            (false, true) => {
                vec![Interval::new(Bound::closed(Expr::int(0)), Bound::closed(Expr::int(0))).ok()?]
            }
            (false, false) => Vec::new(),
        });
    }
    let ratio = Expr::mul(vec![Expr::int(-1), c0, Expr::pow(c2, Expr::int(-1))]);
    let r = Expr::func(FuncKind::Sqrt, vec![ratio]);
    let neg_r = Expr::mul(vec![Expr::int(-1), r.clone()]);
    let lo = if closed {
        Bound::closed(neg_r)
    } else {
        Bound::open(neg_r)
    };
    let hi = if closed {
        Bound::closed(r)
    } else {
        Bound::open(r)
    };
    Some(if outside {
        vec![
            Interval::new(Bound::neg_inf(), lo).ok()?,
            Interval::new(hi, Bound::pos_inf()).ok()?,
        ]
    } else {
        vec![Interval::new(lo, hi).ok()?]
    })
}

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
        (Some(c), None) => (flip_op(*op), right, c),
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
    matches!(e,Expr::Symbol(x) if x==var).then_some(bases)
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
            matches!((r.checked_pow(q as i32),target.checked_pow(degree as i32)),(Ok(a),Ok(b)) if a==b)
        })
}

fn expected_two_base_log_x(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<Vec<Interval>> {
    let (eff_op, lhs, rhs_r) = match (eval_const_exp_rat(right, 0), eval_const_exp_rat(left, 0)) {
        (Some(r), None) => (op, left, r),
        (None, Some(r)) => (flip_op(op), right, r),
        _ => return None,
    };
    let Expr::Add(items) = lhs else { return None };
    let [t1, t2] = items.as_slice() else {
        return None;
    };
    let (c1, b1) = split_log_x(t1, var)?;
    let (c2, b2) = split_log_x(t2, var)?;
    let s_num = exact_log_sum_sign(&ln_combo(&c1, &b2, &c2.neg_val(), &b1))?;
    if s_num == Ordering::Equal {
        return None;
    }
    let s_den = if (b1 > Rat::one()) == (b2 > Rat::one()) {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    let target_op = if s_num == s_den {
        eff_op
    } else {
        flip_op(eff_op)
    };
    let coeff_expr = Expr::add(vec![
        Expr::mul(vec![
            rat_expr(&c1),
            Expr::pow(Expr::func(FuncKind::Ln, vec![rat_expr(&b1)]), Expr::int(-1)),
        ]),
        Expr::mul(vec![
            rat_expr(&c2),
            Expr::pow(Expr::func(FuncKind::Ln, vec![rat_expr(&b2)]), Expr::int(-1)),
        ]),
    ]);
    let bound_expr = Expr::pow(
        Expr::Const(MathConst::E),
        Expr::mul(vec![rat_expr(&rhs_r), Expr::pow(coeff_expr, Expr::int(-1))]),
    );
    let bnd = if matches!(target_op, RelOp::Le | RelOp::Ge) {
        Bound::closed(bound_expr)
    } else {
        Bound::open(bound_expr)
    };
    let iv = if matches!(target_op, RelOp::Gt | RelOp::Ge) {
        Interval::new(bnd, Bound::pos_inf()).ok()?
    } else {
        Interval::new(Bound::open(Expr::int(0)), bnd).ok()?
    };
    Some(vec![iv])
}

fn split_log_x(e: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 && a[0] == Expr::Symbol(var.clone()) => {
            let b = eval_const_exp_rat(&a[1], 0)?;
            (b.is_positive() && !b.is_one()).then_some((Rat::one(), b))
        }
        Expr::Mul(xs) if xs.len() == 2 => {
            let (r, l) = match (eval_const_exp_rat(&xs[0], 0), eval_const_exp_rat(&xs[1], 0)) {
                (Some(r), None) => (r, &xs[1]),
                (None, Some(r)) => (r, &xs[0]),
                _ => return None,
            };
            let (c, b) = split_log_x(l, var)?;
            Some((r.checked_mul(&c).ok()?, b))
        }
        _ => None,
    }
}
