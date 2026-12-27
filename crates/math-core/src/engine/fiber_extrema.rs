//! Optimize a polynomial that is constant across each quadratic fiber.
//! Search computes the remainder modulo u² − sum·u + product by Horner.

use crate::ast::{
    Expr, SymbolId,
    parameter_opt::{Target, Task},
};
use crate::canon::{interval::samples::open_cells, surd::QuadSurd as Q};
use crate::poly::{
    MultiPoly as M, UniPoly,
    quadratic_fiber::Fiber,
    surd_poly::{real_cuts, sort_dedup_surds},
};
use core::cmp::Ordering;

use super::v43_param_ext_util::{clean_expr, rel_holds};

pub(super) fn solve(input: &Expr) -> Option<Expr> {
    let mut task = Task::read(input)?;
    let f = Fiber::read(&mut task)?;
    let mut answers = Vec::new();
    for goal in &task.targets {
        let p = project(&f, &task, goal)?;
        answers.push(optimize(&f, goal, &p)?);
    }
    if answers.len() == 1 {
        answers.pop()
    } else {
        Some(Expr::func_call(SymbolId::new("tuple_expr"), 0, answers))
    }
}

fn project(f: &Fiber, task: &Task<'_>, goal: &Target<'_>) -> Option<UniPoly> {
    let p = f.substitute(task, goal.objective)?;
    let u = &task.pair[0];
    let parts = p.coeffs_in(u);
    let (mut a, mut b) = (M::zero(), M::zero());
    for k in (0..=p.degree_in(u)).rev() {
        // u(a+b·u)+c = c−b·product + (a+b·sum)u.
        let c = parts.get(&k).cloned().unwrap_or_else(M::zero);
        (a, b) = (
            c.checked_sub(&b.checked_mul(&f.product).ok()?).ok()?,
            a.checked_add(&b.checked_mul(&f.sum).ok()?).ok()?,
        );
    }
    if !b.is_zero() {
        return None;
    }
    f.parameter(&a, goal.parameter)
}

fn allowed(f: &Fiber, r: &Q) -> Option<bool> {
    for (op, p) in &f.guards {
        if !rel_holds(*op, p.eval_surd(r).ok()?.sign_real().ok()?) {
            return Some(false);
        }
    }
    Some(true)
}

fn optimize(f: &Fiber, goal: &Target<'_>, p: &UniPoly) -> Option<Expr> {
    let mut pts = Vec::new();
    let slope = p.derivative().ok()?;
    for q in f.guards.iter().map(|(_, q)| q).chain([&slope]) {
        if q.degree().is_some_and(|d| d > 0) {
            pts.extend(real_cuts(q)?);
        }
    }
    let pts = sort_dedup_surds(pts)?;
    let open = open_cells(&pts)?
        .iter()
        .map(|r| allowed(f, r))
        .collect::<Option<Vec<_>>>()?;
    if slope.is_zero() && open.contains(&true) {
        return Some(if goal.arguments {
            f.domain(goal.parameter)
        } else {
            p.to_expr(goal.parameter)
        });
    }
    if let Some(degree) = p.degree().filter(|d| *d > 0) {
        let positive = p.leading_coeff()?.is_positive();
        let lower = positive ^ (degree % 2 == 1);
        if (open[0] && lower != goal.minimum) || (*open.last()? && positive != goal.minimum) {
            return None;
        }
    }
    let mut best = None;
    let mut winners = Vec::new();
    for (i, x) in pts.iter().enumerate() {
        let included = allowed(f, x)?;
        if !included && !open[i] && !open[i + 1] {
            continue;
        }
        let y = p.eval_surd(x).ok()?;
        let order = match &best {
            None => Ordering::Less,
            Some(b) if goal.minimum => y.cmp_real(b).ok()?,
            Some(b) => b.cmp_real(&y).ok()?,
        };
        if order == Ordering::Less {
            best = Some(y);
            winners.clear();
        }
        if included && order != Ordering::Greater {
            winners.push(clean_expr(x.to_expr()));
        }
    }
    // A best limiting value need not be attained.
    if winners.is_empty() {
        return None;
    }
    if !goal.arguments {
        return Some(clean_expr(best?.to_expr()));
    }
    if winners.len() == 1 {
        winners.pop()
    } else {
        Some(Expr::func_call(SymbolId::new("set_list"), 0, winners))
    }
}
