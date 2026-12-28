//! Replay by the quadratic formula. Substitute u=(S+w)/2 and reduce
//! w² to the discriminant. An odd residual would distinguish the roots.
//! Each monotone open cell requires only its adverse one-sided limit.

use super::{
    exact_eval::constant_expr_value,
    interval_roots::{certified_cuts, compare_surds, sorted_critical},
};
use crate::poly::planar::Guards;

use crate::ast::{
    Expr,
    binders::call_args,
    parameter_opt::{Target, Task},
};
use crate::canon::interval::samples::open_cells;
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::{
    MultiPoly as M, UniPoly,
    quadratic_fiber::{Fiber, reduce_square},
};
use core::cmp::Ordering;

pub(super) fn check(input: &Expr, claimed: &Expr) -> Option<bool> {
    let mut task = Task::read(input)?;
    let f = Fiber::read(&mut task)?;
    let answers = if task.targets.len() == 1 {
        std::slice::from_ref(claimed)
    } else {
        call_args(claimed, "tuple_expr", task.targets.len())?
    };
    for (goal, answer) in task.targets.iter().zip(answers) {
        let u = &task.pair[0];
        let half = Rat::from_i64(2).checked_recip().ok()?;
        let root = f
            .sum
            .checked_add(&M::var(u.clone()))
            .ok()?
            .checked_scale(&half)
            .ok()?;
        let expr = f
            .substitute(&task, goal.objective)?
            .substitute_var(u, &root)
            .ok()?;
        let r = reduce_square(&expr, u, &f.discriminant)?;
        let p = f.parameter(&r, goal.parameter)?;
        if !prove(&f, goal, &p, answer)? {
            return Some(false);
        }
    }
    Some(true)
}

fn arguments(claimed: &Expr) -> Option<Vec<Q>> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = claimed
        && name.as_str() == "set_list"
        && args.len() > 1
    {
        let points = args
            .iter()
            .map(constant_expr_value)
            .collect::<Option<_>>()?;
        let distinct = sorted_critical(points)?;
        return (distinct.len() == args.len()).then_some(distinct);
    }
    Some(vec![constant_expr_value(claimed)?])
}

pub(super) struct Contact {
    flat: bool,
    points: Vec<Q>,
}

/// Verify a weak bound on every admissible cell. Empty branches are
/// neutral. Attainment may be proved by a different branch.
pub(super) fn bound(p: &UniPoly, guards: &Guards, minimum: bool, value: &Q) -> Option<Contact> {
    let dp = p.derivative().ok()?;
    let mut pts = certified_cuts(&dp)?;
    for (_, q) in guards {
        pts.extend(certified_cuts(q)?);
    }
    let pts = sorted_critical(pts)?;
    let mut hit = Contact {
        flat: false,
        points: Vec::new(),
    };
    let allowed = |x: &Q| -> Option<bool> {
        for (op, q) in guards {
            let sign = q.eval_surd(x).ok()?.sign_real().ok()?;
            if !op.accepts(sign) {
                return Some(false);
            }
        }
        Some(true)
    };
    let check = |x: &Q| -> Option<bool> {
        let ord = compare_surds(&p.eval_surd(x).ok()?, value)?;
        if ord == Ordering::Equal {
            return Some(true);
        }
        ((ord == Ordering::Greater) == minimum).then_some(false)
    };
    for (i, u) in open_cells(&pts)?.iter().enumerate() {
        if !allowed(u)? {
            continue;
        }
        let sign = dp.eval_surd(u).ok()?.sign_real().ok()?;
        if sign == Ordering::Equal {
            if !dp.is_zero() {
                return None;
            }
            hit.flat = check(u)?;
            return Some(hit);
        }
        // On a strictly monotone component check its adverse limit.
        // A missing finite endpoint means unbounded growth.
        let j = if (sign == Ordering::Greater) == minimum {
            i.checked_sub(1)?
        } else {
            i
        };
        check(pts.get(j)?)?;
    }
    for x in pts {
        if allowed(&x)? && check(&x)? {
            hit.points.push(x);
        }
    }
    Some(hit)
}

fn prove(f: &Fiber, goal: &Target<'_>, p: &UniPoly, answer: &Expr) -> Option<bool> {
    let value = if !goal.arguments {
        constant_expr_value(answer)?
    } else if p.degree().is_none_or(|d| d == 0) {
        Q::from_rat(&p.coeff(0))
    } else {
        p.eval_surd(arguments(answer)?.first()?).ok()?
    };
    let Some(hit) = bound(p, &f.guards, goal.minimum, &value) else {
        return Some(false);
    };
    if !goal.arguments {
        return Some(hit.flat || !hit.points.is_empty());
    }
    if hit.flat {
        return Some(*answer == f.domain(goal.parameter));
    }
    let args = arguments(answer)?;
    if args.len() != hit.points.len() {
        return Some(false);
    }
    for (a, b) in args.iter().zip(hit.points) {
        if compare_surds(a, &b)? != Ordering::Equal {
            return Some(false);
        }
    }
    Some(!args.is_empty())
}
