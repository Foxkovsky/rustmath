//! Replay by the quadratic formula. Substitute u=(S+w)/2 and reduce
//! w² to the discriminant. An odd residual would distinguish the roots.
//! Each monotone open cell requires only its adverse one-sided limit.

use super::super::{
    exact_eval::constant_expr_value,
    interval_roots::{certified_cuts, compare_surds, sorted_critical},
};
use super::v43_param_ext_verify_util::v_rel_holds;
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

fn admissible(f: &Fiber, point: &Q) -> Option<bool> {
    for (op, q) in &f.guards {
        let s = q.eval_surd(point).ok()?.sign_real().ok()?;
        if !v_rel_holds(*op, s) {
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

fn prove(f: &Fiber, goal: &Target<'_>, p: &UniPoly, answer: &Expr) -> Option<bool> {
    let dp = p.derivative().ok()?;
    let mut pts = certified_cuts(&dp)?;
    for (_, q) in &f.guards {
        pts.extend(certified_cuts(q)?);
    }
    let pts = sorted_critical(pts)?;
    let probes = open_cells(&pts)?;
    let mut limits = Vec::new();
    for (i, u) in probes.iter().enumerate() {
        if !admissible(f, u)? {
            continue;
        }
        let sign = dp.eval_surd(u).ok()?.sign_real().ok()?;
        if sign == Ordering::Equal {
            if !dp.is_zero() {
                return None;
            }
            return Some(if goal.arguments {
                *answer == f.domain(goal.parameter)
            } else {
                let got = constant_expr_value(answer)?;
                compare_surds(&p.eval_surd(u).ok()?, &got)? == Ordering::Equal
            });
        }
        // A nonconstant polynomial has no finite limit at infinity.
        let j = if (sign == Ordering::Greater) == goal.minimum {
            i.checked_sub(1)?
        } else {
            i
        };
        limits.push(pts.get(j)?);
    }
    compare_claim(f, goal, p, answer, &pts, limits)
}

fn compare_claim(
    f: &Fiber,
    goal: &Target<'_>,
    p: &UniPoly,
    answer: &Expr,
    pts: &[Q],
    limits: Vec<&Q>,
) -> Option<bool> {
    let mut args = Vec::new();
    let value = if goal.arguments {
        args = arguments(answer)?;
        p.eval_surd(args.first()?).ok()?
    } else {
        constant_expr_value(answer)?
    };
    let violates = if goal.minimum {
        Ordering::Less
    } else {
        Ordering::Greater
    };
    let order = |x: &Q| compare_surds(&p.eval_surd(x).ok()?, &value);
    for x in limits {
        if order(x)? == violates {
            return Some(false);
        }
    }
    let mut count = 0;
    for x in pts {
        if !admissible(f, x)? {
            continue;
        }
        let cmp = order(x)?;
        if cmp == violates {
            return Some(false);
        }
        if cmp == Ordering::Equal {
            if goal.arguments && compare_surds(args.get(count)?, x)? != Ordering::Equal {
                return Some(false);
            }
            count += 1;
        }
    }
    Some(count > 0 && (!goal.arguments || count == args.len()))
}
