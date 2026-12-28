//! Variable bases with polynomial exponents, reciprocal logarithms and
//! nested comparisons. Algebraic log levels and equal bases use the
//! real order cover.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{finish, intervals_from_checks, relation, roots_of, sorted_roots};
use super::ineq_log_sum_parse::push_unique;
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::num_error;

#[path = "ineq_varbase_helpers.rs"]
mod helpers;

pub(super) use helpers::{
    const_rat, log_const_base, log_pair, poly_pow, push_base_guards, push_rat_pos, rat_parts,
};

pub(super) struct Rationalized {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_clauses: Vec<Vec<UniPoly>>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) guards: Vec<Constraint>,
}

/// Solves a variable-base logarithmic or exponential inequality on its exact domain.
pub(super) fn solve_varbase(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq {
        return Ok(None);
    }
    let Some(plan) = parse_varbase(op, left, right, var)? else {
        return Ok(None);
    };
    let mut critical = Vec::new();
    let mut chart_points: Vec<ChartPoint> = Vec::new();
    for p in &plan.equiv_factors {
        critical.extend(roots_of(p)?);
        chart_points.extend(m2_sign_chart::poly_points(p, false)?);
    }
    for clause in &plan.pos_clauses {
        for p in clause {
            critical.extend(roots_of(p)?);
            chart_points.extend(m2_sign_chart::poly_points(p, true)?);
        }
    }
    for p in &plan.neq_polys {
        critical.extend(roots_of(p)?);
        chart_points.extend(m2_sign_chart::poly_points(p, true)?);
    }
    let critical = sorted_roots(critical)?;
    let intervals =
        intervals_from_checks(&critical, |s| eval_plan(&plan, s), |r| eval_plan(&plan, r))?;
    let chart_guards = plan.guards.clone();
    let mut result = finish(current, var, intervals, plan.guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

fn product_sign(polys: &[UniPoly], pt: &QuadSurd) -> Result<Ordering, Unsupported> {
    let mut sign = Ordering::Greater;
    for p in polys {
        match p.eval_surd(pt)?.sign_real()? {
            Ordering::Equal => return Ok(Ordering::Equal),
            Ordering::Less => sign = sign.reverse(),
            Ordering::Greater => {}
        }
    }
    Ok(sign)
}

fn eval_plan(plan: &Rationalized, pt: &QuadSurd) -> Result<bool, Unsupported> {
    for clause in &plan.pos_clauses {
        if product_sign(clause, pt)? != Ordering::Greater {
            return Ok(false);
        }
    }
    for p in &plan.neq_polys {
        if p.eval_surd(pt)?.sign_real()? == Ordering::Equal {
            return Ok(false);
        }
    }
    Ok(plan.op.accepts(product_sign(&plan.equiv_factors, pt)?))
}

fn parse_varbase(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    if let Some(r) = try_recip_log_base(op, left, right, var)? {
        return Ok(Some(r));
    }
    if let Some(r) = try_recip_log_base(op.converse(), right, left, var)? {
        return Ok(Some(r));
    }
    if let Some(r) = try_varbase_exp_exp(op, left, right, var)? {
        return Ok(Some(r));
    }
    super::ineq_varbase_ext::parse_extended(op, left, right, var)
}

fn try_varbase_exp_exp(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Expr::Pow(bl_e, pl_e), Expr::Pow(br_e, pr_e)) = (left, right) else {
        return Ok(None);
    };
    if !bl_e.free_symbols().contains(var)
        || (!pl_e.free_symbols().contains(var) && !pr_e.free_symbols().contains(var))
    {
        return Ok(None);
    }
    let (Some((bn1, bd1)), Some((bn2, bd2)), Some((pl_n, pl_d)), Some((pr_n, pr_d))) = (
        rat_parts(bl_e, var)?,
        rat_parts(br_e, var)?,
        rat_parts(pl_e, var)?,
        rat_parts(pr_e, var)?,
    ) else {
        return Ok(None);
    };
    if bn1.checked_mul(&bd2)? != bn2.checked_mul(&bd1)?
        || (bn1.degree().unwrap_or(0) == 0 && bd1.degree().unwrap_or(0) == 0)
    {
        return Ok(None);
    }
    let (mut pos_clauses, mut neq_polys, mut guards) = (Vec::new(), Vec::new(), Vec::new());
    push_rat_pos(
        &bn1,
        &bd1,
        bl_e,
        var,
        &mut pos_clauses,
        &mut neq_polys,
        &mut guards,
    );
    for d in [&pl_d, &pr_d] {
        if d.degree().unwrap_or(0) > 0 {
            neq_polys.push(d.clone());
            push_unique(&mut guards, Constraint::non_zero(d.to_expr(var)));
        }
    }
    let b_m1 = bn1.checked_sub(&bd1)?;
    let diff = pl_n
        .checked_mul(&pr_d)?
        .checked_sub(&pr_n.checked_mul(&pl_d)?)?;
    Ok(Some(Rationalized {
        op,
        equiv_factors: vec![b_m1, bd1, diff, pl_d, pr_d],
        pos_clauses,
        neq_polys,
        guards,
    }))
}

fn exact_int_log(target: &Rat, base: &Rat) -> Option<i32> {
    if !target.is_positive() || !base.is_positive() || base.is_one() {
        return None;
    }
    (-8..=8).find(|&k| base.checked_pow(k).ok().as_ref() == Some(target))
}

fn try_recip_log_base(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Rationalized>, Unsupported> {
    let (Some((arg_l, a)), Some((arg_r, base_r))) = (log_const_base(left), log_pair(right)) else {
        return Ok(None);
    };
    if !base_r.free_symbols().contains(var) || !arg_r.free_symbols().is_empty() {
        return Ok(None);
    }
    let Some(target) = const_rat(arg_r) else {
        return Ok(None);
    };
    let Some(k) = exact_int_log(&target, &a) else {
        return Ok(None);
    };
    let (Some(b_l), Some(b_r)) = (
        UniPoly::from_expr(arg_l, var)?,
        UniPoly::from_expr(base_r, var)?,
    ) else {
        return Ok(None);
    };
    if b_l != b_r || b_l.degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let b_m1 = b_l.checked_sub(&UniPoly::one())?;
    let eff_op = op.converse_if(a < Rat::one());
    let equiv_factors = if k <= 0 {
        vec![b_m1.clone()]
    } else {
        let m = (k as f64).sqrt().round() as i32;
        if m * m != k {
            return Ok(None);
        }
        let f1 = b_l.checked_sub(&UniPoly::constant(a.checked_pow(m).map_err(num_error)?))?;
        let f2 = b_l.checked_sub(&UniPoly::constant(a.checked_pow(-m).map_err(num_error)?))?;
        vec![b_m1.clone(), f1, f2]
    };
    let guards = vec![
        Constraint::positive(base_r.clone()),
        Constraint::non_zero(b_m1.to_expr(var)),
    ];
    Ok(Some(Rationalized {
        op: eff_op,
        equiv_factors,
        pos_clauses: vec![vec![b_l]],
        neq_polys: vec![b_m1],
        guards,
    }))
}
