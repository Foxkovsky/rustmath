//! Independent TCB verification for reducible-base logarithmic sum and
//! squared/abs single-log inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{eval_const_exp_rat, rat_expr};
use super::ineq_log_sum_parse::{FactorSign, MAX_DEG, has_var_log, rat_log_sum};

use super::interval_scan::{rel_parts, roots_of, sorted_critical};
use super::sturm;

pub(super) struct LogSignModel {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_polys: Vec<UniPoly>,
    pub(super) neq_polys: Vec<UniPoly>,
}

impl LogSignModel {
    pub(super) fn holds_at(&self, pt: &QuadSurd) -> Option<bool> {
        model_holds_at(self, pt)
    }

    pub(super) fn certified_critical(&self) -> Option<Vec<QuadSurd>> {
        let mut crit = Vec::new();
        for p in self
            .equiv_factors
            .iter()
            .chain(&self.pos_polys)
            .chain(&self.neq_polys)
        {
            collect_certified_roots(p, &mut crit)?;
        }
        sorted_critical(crit)
    }
}

fn build_model(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogSignModel> {
    if let Some(m) = try_sq_abs(op, left, right, var) {
        return Some(m);
    }
    if let Some(m) = try_sq_abs(op.converse(), right, left, var) {
        return Some(m);
    }
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let sub = rat_log_sum(&diff, var)?;
    (sub.sign_poly.degree().unwrap_or(0) <= MAX_DEG).then_some(LogSignModel {
        op,
        equiv_factors: vec![sub.sign_poly],
        pos_polys: sub.pos_polys,
        neq_polys: sub.neq_polys,
    })
}

fn empty_model(op: RelOp) -> LogSignModel {
    LogSignModel {
        op,
        equiv_factors: Vec::new(),
        pos_polys: Vec::new(),
        neq_polys: Vec::new(),
    }
}

fn push_unique_poly(vec: &mut Vec<UniPoly>, p: UniPoly) {
    if !vec.contains(&p) {
        vec.push(p);
    }
}

fn absorb(model: &mut LogSignModel, sub: FactorSign) {
    model.equiv_factors.push(sub.sign_poly);
    for p in sub.pos_polys {
        push_unique_poly(&mut model.pos_polys, p);
    }
    for p in sub.neq_polys {
        push_unique_poly(&mut model.neq_polys, p);
    }
}

fn try_sq_abs(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogSignModel> {
    let rhs_r = eval_const_exp_rat(right, 0)?;
    if !rhs_r.is_positive() {
        return None;
    }
    let (inner, bound) = match left {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => (args[0].clone(), rhs_r),
        Expr::Pow(b, e) if eval_const_exp_rat(e, 0).is_some_and(|k| k == Rat::from_i64(2)) => {
            let sq = QuadSurd::from_sqrt_rat(&rhs_r).ok()?;
            if !sq.b().is_zero() {
                return None;
            }
            (b.as_ref().clone(), sq.a().clone())
        }
        _ => return None,
    };
    let b_expr = rat_expr(&bound);
    let f1 = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), b_expr.clone()]),
    ]);
    let f2 = Expr::add(vec![inner, b_expr]);
    let mut model = empty_model(op);
    for f in [&f1, &f2] {
        absorb(&mut model, rat_log_sum(f, var)?);
    }
    Some(model)
}

/// Critical points for a reducible-base log inequality member inside an inequality system.
pub(super) fn system_member_critical(item: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let (op, left, right) = rel_parts(item)?;
    if op == RelOp::Eq || !has_var_log(item, var) {
        return None;
    }
    build_model(op, left, right, var)?.certified_critical()
}

/// Exact truth value of a reducible-base log inequality member at `pt`.
pub(super) fn system_member_holds(item: &Expr, var: &SymbolId, pt: &QuadSurd) -> Option<bool> {
    let (op, left, right) = rel_parts(item)?;
    if op == RelOp::Eq || !has_var_log(item, var) {
        return None;
    }
    build_model(op, left, right, var)?.holds_at(pt)
}

fn collect_certified_roots(poly: &UniPoly, crit: &mut Vec<QuadSurd>) -> Option<()> {
    if poly.is_zero() {
        return Some(());
    }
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

fn model_holds_at(model: &LogSignModel, pt: &QuadSurd) -> Option<bool> {
    for p in &model.pos_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? != Ordering::Greater {
            return Some(false);
        }
    }
    for p in &model.neq_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
            return Some(false);
        }
    }
    let s = product_sign(&model.equiv_factors, pt)?;
    Some(model.op.accepts(s))
}
