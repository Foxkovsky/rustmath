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

use crate::poly::planar::Guards;
fn clean_expr(expr: Expr) -> Expr {
    crate::canon::canon(&expr).unwrap_or(expr)
}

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

pub(super) struct Extreme {
    /// None denotes an empty feasible set. An empty list of arguments
    /// with a value denotes a finite unattained limit.
    pub value: Option<Q>,
    pub points: Vec<Q>,
    flat: bool,
}

fn allowed(guards: &Guards, r: &Q) -> Option<bool> {
    for (op, p) in guards {
        if !op.accepts(p.eval_surd(r).ok()?.sign_real().ok()?) {
            return Some(false);
        }
    }
    Some(true)
}

fn optimize(f: &Fiber, goal: &Target<'_>, p: &UniPoly) -> Option<Expr> {
    let mut best = search(p, &f.guards, goal.minimum)?;
    if best.points.is_empty() {
        return None;
    }
    if !goal.arguments {
        return Some(clean_expr(best.value?.to_expr()));
    }
    if best.flat {
        return Some(f.domain(goal.parameter));
    }
    if best.points.len() == 1 {
        return Some(clean_expr(best.points.pop()?.to_expr()));
    }
    let args = best
        .points
        .into_iter()
        .map(|x| clean_expr(x.to_expr()))
        .collect();
    Some(Expr::func_call(SymbolId::new("set_list"), 0, args))
}

pub(super) fn search(p: &UniPoly, guards: &Guards, minimum: bool) -> Option<Extreme> {
    let mut pts = Vec::new();
    let slope = p.derivative().ok()?;
    for q in guards.iter().map(|(_, q)| q).chain([&slope]) {
        if q.degree().is_some_and(|d| d > 0) {
            pts.extend(real_cuts(q)?);
        }
    }
    let pts = sort_dedup_surds(pts)?;
    let samples = open_cells(&pts)?;
    let open = samples
        .iter()
        .map(|r| allowed(guards, r))
        .collect::<Option<Vec<_>>>()?;
    if slope.is_zero()
        && let Some(i) = open.iter().position(|v| *v)
    {
        let v = p.eval_surd(&samples[i]).ok()?;
        return Some(Extreme {
            value: Some(v),
            points: vec![samples[i].clone()],
            flat: true,
        });
    }
    if let Some(degree) = p.degree().filter(|d| *d > 0) {
        let positive = p.leading_coeff()?.is_positive();
        let lower = positive ^ (degree % 2 == 1);
        if (open[0] && lower != minimum) || (*open.last()? && positive != minimum) {
            return None;
        }
    }
    let mut best = Extreme {
        value: None,
        points: vec![],
        flat: false,
    };
    for (i, x) in pts.iter().enumerate() {
        let included = allowed(guards, x)?;
        if !included && !open[i] && !open[i + 1] {
            continue;
        }
        let y = p.eval_surd(x).ok()?;
        let order = match &best.value {
            None => Ordering::Less,
            Some(b) if minimum => y.cmp_real(b).ok()?,
            Some(b) => b.cmp_real(&y).ok()?,
        };
        if order == Ordering::Less {
            best.value = Some(y);
            best.points.clear();
        }
        if included && order != Ordering::Greater {
            best.points.push(x.clone());
        }
    }
    Some(best)
}
