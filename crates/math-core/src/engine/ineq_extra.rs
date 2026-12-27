//! Absolute-value inequality kernel and shared sign-chart helpers.

use core::cmp::Ordering;

pub(super) use super::ineq_roots::{
    finish, intervals_from_checks, roots_of, sample_between, sorted_roots,
};
use super::kernels::KernelOutcome;
use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(crate) fn relation(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}

pub(crate) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(crate) fn holds(op: RelOp, sign: Ordering) -> bool {
    match op {
        RelOp::Neq => sign != Ordering::Equal,
        RelOp::Lt => sign == Ordering::Less,
        RelOp::Le => sign != Ordering::Greater,
        RelOp::Gt => sign == Ordering::Greater,
        RelOp::Ge => sign != Ordering::Less,
        RelOp::Eq => sign == Ordering::Equal,
    }
}

fn minus_one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(-1))
}

fn abs_surd(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    if value.sign_real()? == Ordering::Less {
        value.checked_mul(&minus_one())
    } else {
        Ok(value.clone())
    }
}

fn abs_argument(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.first(),
        _ => None,
    }
}

fn abs_holds(
    op: RelOp,
    first: &UniPoly,
    second: &UniPoly,
    second_is_abs: bool,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let left = abs_surd(&first.eval_surd(point)?)?;
    let right = second.eval_surd(point)?;
    let right = if second_is_abs {
        abs_surd(&right)?
    } else {
        right
    };
    Ok(holds(op, left.checked_sub(&right)?.sign_real()?))
}

fn abs_offset(argument: &Expr) -> Option<(&Expr, QuadSurd)> {
    if let Some(inner) = abs_argument(argument) {
        return Some((inner, QuadSurd::from_rat(&Rat::zero())));
    }
    let Expr::Add(items) = argument else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    for (candidate, offset) in [(first, second), (second, first)] {
        if let Some(inner) = abs_argument(candidate)
            && let Some(value) = QuadSurd::try_from_expr(offset).ok().flatten()
            && value.b().is_zero()
        {
            return Some((inner, value));
        }
    }
    None
}

/// Critical points for `||linear| + offset| op constant`.
fn nested_abs_intervals(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Interval>>, Unsupported> {
    let Some((original_op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (argument, other) = if let Some(argument) = abs_argument(left) {
        (argument, right)
    } else if let Some(argument) = abs_argument(right) {
        (argument, left)
    } else {
        return Ok(None);
    };
    let Some((inner, offset)) = abs_offset(argument) else {
        return Ok(None);
    };
    let Some(inner) = UniPoly::from_expr(inner, var)? else {
        return Ok(None);
    };
    if inner.degree().is_none_or(|degree| degree > 1) {
        return Ok(None);
    }
    let Some(bound) = QuadSurd::try_from_expr(other)? else {
        return Ok(None);
    };
    let mut critical = roots_of(&inner)?;
    let slope = inner.coeff(1);
    let intercept = inner.coeff(0);
    if !slope.is_zero() {
        for radius in [
            bound.checked_sub(&offset)?,
            QuadSurd::from_rat(&Rat::from_i64(-1))
                .checked_mul(&bound)?
                .checked_sub(&offset)?,
        ] {
            if radius.sign_real()? == Ordering::Less {
                continue;
            }
            for direction in [
                QuadSurd::from_rat(&Rat::one()),
                QuadSurd::from_rat(&Rat::from_i64(-1)),
            ] {
                let target = radius
                    .checked_mul(&direction)?
                    .checked_sub(&QuadSurd::from_rat(&intercept))?;
                critical.push(target.checked_div(&QuadSurd::from_rat(&slope))?);
            }
        }
    }
    let critical = sorted_roots(critical)?;
    let residual = super::alg_eq::difference(left, right);
    let check = |point: &QuadSurd| -> Result<bool, Unsupported> {
        let Some(value) = crate::verify::eval_at_point(&residual, var, point) else {
            return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
        };
        Ok(holds(original_op, value.sign_real()?))
    };
    intervals_from_checks(&critical, check, check).map(Some)
}

/// Solves `|f(x)| op g(x)` and `|f(x)| op |g(x)|` over the reals.
pub(crate) fn abs_solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some((original_op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (op, argument, other) = if let Some(argument) = abs_argument(left) {
        (original_op, argument, right)
    } else if let Some(argument) = abs_argument(right) {
        (flip_op(original_op), argument, left)
    } else {
        if let Some(out) = super::ineq_abs_piecewise::solve(current, problem, var)? {
            return Ok(Some(out));
        }
        return super::ineq_rad_pair::solve_rad_pair(current, problem, var);
    };
    if UniPoly::from_expr(argument, var)?.is_none()
        && let Some(intervals) = nested_abs_intervals(problem, var)?
    {
        return finish(current, var, intervals, Vec::new());
    }
    let Some(first) = UniPoly::from_expr(argument, var)? else {
        return super::ineq_abs_piecewise::solve(current, problem, var);
    };
    let (second_expr, second_is_abs) = match abs_argument(other) {
        Some(inner) => (inner, true),
        None => (other, false),
    };
    let Some(second) = UniPoly::from_expr(second_expr, var)? else {
        return super::ineq_abs_piecewise::solve(current, problem, var);
    };
    let mut critical = roots_of(&first)?;
    critical.extend(roots_of(&second)?);
    let sum = Expr::add(vec![argument.clone(), second_expr.clone()]);
    let difference = Expr::add(vec![
        argument.clone(),
        Expr::mul(vec![Expr::int(-1), second_expr.clone()]),
    ]);
    for expr in [&sum, &difference] {
        if let Some(poly) = UniPoly::from_expr(expr, var)? {
            critical.extend(roots_of(&poly)?);
        }
    }
    let critical = sorted_roots(critical)?;
    let intervals = intervals_from_checks(
        &critical,
        |point| abs_holds(op, &first, &second, second_is_abs, point),
        |point| abs_holds(op, &first, &second, second_is_abs, point),
    )?;
    let chart_points = super::m2_sign_chart::points_of(critical.iter().cloned());
    let result = finish(current, var, intervals, Vec::new())?;
    let mut steps = super::ineq_steps::sign_chart_steps(current, var, problem, &critical);
    if !second_is_abs
        && first.degree() == Some(1)
        && second.degree() == Some(0)
        && let Some((Some("ineq_find_critical_points"), step)) = steps.first_mut()
    {
        super::ineq_steps_build::abs_boundaries(step, var, &first, &second.coeff(0));
    }
    super::ineq_steps::attach_chart(result, problem, var, original_op, chart_points, &[], steps)
}
