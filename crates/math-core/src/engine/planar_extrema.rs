//! Project polynomial curves and sides of vertical intervals onto the
//! univariate search. Retain the best limit even across disjoint pieces.
use crate::ast::Expr;
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::{
    MultiPoly as M, UniPoly as U,
    planar::{Dense, Problem},
};
use core::cmp::Ordering;

use super::fiber_extrema::{Extreme, search};

struct Candidate {
    value: Q,
    point: Option<[Q; 2]>,
}

fn choose(
    best: &mut Option<Candidate>,
    r: Extreme,
    axis: usize,
    height: &U,
    minimum: bool,
) -> Option<()> {
    let Some(value) = r.value else {
        return Some(());
    };
    if let Some(old) = best {
        let cmp = value.cmp_real(&old.value).ok()?;
        if cmp == Ordering::Equal {
            if old.point.is_some() {
                return Some(());
            }
        } else if (cmp == Ordering::Less) != minimum {
            return Some(());
        }
    }
    let point = if let Some(x) = r.points.into_iter().next() {
        let y = height.eval_surd(&x).ok()?;
        Some(if axis == 0 { [x, y] } else { [y, x] })
    } else {
        None
    };
    *best = Some(Candidate { value, point });
    Some(())
}

fn visit(task: &Problem, axis: usize, height: &U, best: &mut Option<Candidate>) -> Option<()> {
    let eval = |p: &M| task.dense(p, axis)?.eval_at_x_poly(height);
    let mut guards = task
        .conditions
        .iter()
        .map(|(op, p)| Some((*op, eval(p)?)))
        .collect::<Option<Vec<_>>>()?;
    let p = eval(&task.objective)?;
    if task.absolute {
        for part in [p.clone(), p.checked_neg().ok()?] {
            guards.push((crate::ast::RelOp::Ge, part.clone()));
            choose(
                best,
                search(&part, &guards, task.minimum)?,
                axis,
                height,
                task.minimum,
            )?;
            guards.pop();
        }
    } else {
        choose(
            best,
            search(&p, &guards, task.minimum)?,
            axis,
            height,
            task.minimum,
        )?;
    }
    Some(())
}

fn root(p: &Dense) -> Option<U> {
    let d = p.coeff(1);
    if p.deg_x() != Some(1) || d.degree() != Some(0) {
        return None;
    }
    p.coeff(0)
        .checked_scale(&d.coeff(0).neg_val().checked_recip().ok()?)
        .ok()
}

fn curve(task: &Problem, factor: &M, best: &mut Option<Candidate>) -> Option<()> {
    for axis in 0..2 {
        if let Some(height) = root(&task.dense(factor, axis)?) {
            return visit(task, axis, &height, best);
        }
    }
    None
}

fn slices(task: &Problem, axis: usize) -> Option<Candidate> {
    if task.absolute {
        return None;
    }
    let p = task.dense(&task.objective, axis)?;
    let mut curves = Vec::new();
    for (_, q) in &task.conditions {
        let g = task.dense(q, axis)?;
        if g.deg_x().is_some_and(|d| d > 0) {
            curves.push(root(&g)?);
        }
    }
    match p.deg_x() {
        Some(2) => {
            let slope = p.coeff(2).checked_scale(&Rat::from_i64(2)).ok()?;
            curves.push(root(&Dense::from_coeffs(vec![p.coeff(1), slope]))?);
        }
        None | Some(0) if curves.is_empty() => curves.push(U::zero()),
        Some(d) if d > 2 => return None,
        _ => {}
    }
    let mut best = None;
    for height in curves {
        visit(task, axis, &height, &mut best)?;
    }
    best
}

pub(super) fn solve(input: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let task = Problem::read(input)?;
    let best = if task.factors.is_empty() {
        (0..2).find_map(|i| slices(&task, i))?
    } else {
        let mut best = None;
        for factor in &task.factors {
            curve(&task, factor, &mut best)?;
        }
        best?
    };
    Some((
        best.value.to_expr(),
        best.point?.iter().map(Q::to_expr).collect(),
    ))
}
