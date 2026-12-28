//! Independent TCB verifier for variable-base logarithmic and exponential inequalities.
//!
//! Zero `canon::eval` imports; reconstructs the exact factored rationalized polynomials
//! and domain conditions directly from the original problem, verifies every required
//! domain guard is present in `ctx.active_domain`, and checks complete Sturm root
//! isolation on every factor plus exact canonical interval agreement.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::sturm;

#[path = "ineq_varbase_verify_helpers.rs"]
mod helpers;

pub(super) use helpers::{
    assemble_intervals, intervals_match, log_const_base, poly_pow, rat_parts,
};
use helpers::{has_nonzero_guard, has_positive_guard};

pub(super) struct VarBaseModel {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_clauses: Vec<Vec<UniPoly>>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) req_pos_exprs: Vec<Expr>,
    pub(super) req_neq_exprs: Vec<Expr>,
}

/// Independently verifies a variable-base logarithmic or exponential inequality.
pub(super) fn check_varbase(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    let model = super::ineq_varbase_verify_ext::parse_extended(op, left, right, var)?;
    for pos in &model.req_pos_exprs {
        if !has_positive_guard(ctx, pos) {
            return Some(Some(VerifyFailure::IntervalSignMismatch));
        }
    }
    for neq in &model.req_neq_exprs {
        if !has_nonzero_guard(ctx, neq, var) {
            return Some(Some(VerifyFailure::IntervalSignMismatch));
        }
    }
    let expected = build_expected_intervals(&model)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(exp, got)| intervals_match(exp, got));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies an empty solution set for a variable-base log/exp inequality.
pub(crate) fn check_varbase_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    super::ineq_varbase_verify_ext::parse_extended(op, left, right, var)
        .and_then(|model| build_expected_intervals(&model))
        .is_some_and(|intervals| intervals.is_empty())
}

fn collect_certified_roots(poly: &UniPoly, crit: &mut Vec<QuadSurd>) -> Option<()> {
    let rs = roots_of(poly)?;
    if sturm::real_root_count(poly) != Ok(rs.len()) {
        return None;
    }
    crit.extend(rs);
    Some(())
}

fn product_sign(polys: &[UniPoly], pt: &QuadSurd) -> Option<Ordering> {
    let mut sign = Ordering::Greater;
    for p in polys {
        match p.eval_surd(pt).ok()?.sign_real().ok()? {
            Ordering::Equal => return Some(Ordering::Equal),
            Ordering::Less => sign = sign.reverse(),
            Ordering::Greater => {}
        }
    }
    Some(sign)
}

fn build_expected_intervals(model: &VarBaseModel) -> Option<Vec<Interval>> {
    let mut crit = Vec::new();
    for p in &model.equiv_factors {
        collect_certified_roots(p, &mut crit)?;
    }
    for clause in &model.pos_clauses {
        for p in clause {
            collect_certified_roots(p, &mut crit)?;
        }
    }
    for p in &model.neq_polys {
        collect_certified_roots(p, &mut crit)?;
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let holds = |pt: &QuadSurd| -> Option<bool> {
        for clause in &model.pos_clauses {
            if product_sign(clause, pt)? != Ordering::Greater {
                return Some(false);
            }
        }
        for p in &model.neq_polys {
            if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
                return Some(false);
            }
        }
        let s = product_sign(&model.equiv_factors, pt)?;
        Some(match model.op {
            RelOp::Lt => s == Ordering::Less,
            RelOp::Le => s != Ordering::Greater,
            RelOp::Gt => s == Ordering::Greater,
            RelOp::Ge => s != Ordering::Less,
            RelOp::Neq => s != Ordering::Equal,
            RelOp::Eq => s == Ordering::Equal,
        })
    };
    let mut cell_ok = Vec::with_capacity(samples.len());
    for s in &samples {
        cell_ok.push(holds(s)?);
    }
    let mut root_ok = Vec::with_capacity(critical.len());
    for r in &critical {
        root_ok.push(holds(r)?);
    }
    assemble_intervals(&critical, &cell_ok, &root_ok)
}

pub(super) fn log_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn push_rat_pos(
    num: &UniPoly,
    den: &UniPoly,
    raw: &Expr,
    var: &SymbolId,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    req_pos: &mut Vec<Expr>,
    req_neq: &mut Vec<Expr>,
) {
    req_pos.push(raw.clone());
    if den.degree().unwrap_or(0) > 0 {
        pos_clauses.push(vec![num.clone(), den.clone()]);
        neq_polys.push(den.clone());
        req_neq.push(den.to_expr(var));
    } else if den.leading_coeff().is_some_and(|c| c.is_negative()) {
        pos_clauses.push(vec![num.clone(), den.clone()]);
    } else {
        pos_clauses.push(vec![num.clone()]);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn push_base_req(
    bn: &UniPoly,
    bd: &UniPoly,
    raw_base: &Expr,
    var: &SymbolId,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    req_pos: &mut Vec<Expr>,
    req_neq: &mut Vec<Expr>,
) -> Option<UniPoly> {
    push_rat_pos(
        bn,
        bd,
        raw_base,
        var,
        pos_clauses,
        neq_polys,
        req_pos,
        req_neq,
    );
    let b_m1 = bn.checked_sub(bd).ok()?;
    neq_polys.push(b_m1.clone());
    let neq_e = if bd.degree().unwrap_or(0) == 0 && bd.leading_coeff() == Some(&Rat::one()) {
        b_m1.to_expr(var)
    } else {
        Expr::add(vec![raw_base.clone(), Expr::int(-1)])
    };
    req_neq.push(neq_e);
    Some(b_m1)
}
