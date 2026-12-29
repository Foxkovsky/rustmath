//! Generalized reducible-base logarithmic sum and squared/abs single-log
//! inequality solver via exact sign rationalization.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::eval_const_rat;
use super::ineq_extra::{finish, intervals_from_checks, relation, roots_of, sorted_roots};
use super::ineq_log_sum_parse::{
    FactorSign, MAX_DEG, has_var_log, push_unique, rationalize_log_sum,
};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::rat_expr;

pub(super) struct RationalizedIneq {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_polys: Vec<UniPoly>,
    pub(super) nonneg_polys: Vec<UniPoly>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) guards: Vec<Constraint>,
}

impl RationalizedIneq {
    pub(super) fn holds_at(&self, pt: &QuadSurd) -> Result<bool, Unsupported> {
        for p in &self.pos_polys {
            if p.eval_surd(pt)?.sign_real()? != Ordering::Greater {
                return Ok(false);
            }
        }
        for p in &self.nonneg_polys {
            if p.eval_surd(pt)?.sign_real()? == Ordering::Less {
                return Ok(false);
            }
        }
        for p in &self.neq_polys {
            if p.eval_surd(pt)?.sign_real()? == Ordering::Equal {
                return Ok(false);
            }
        }
        Ok(self.op.accepts(product_sign(&self.equiv_factors, pt)?))
    }

    pub(super) fn collect_points(
        &self,
        critical: &mut Vec<QuadSurd>,
        chart_points: &mut Vec<ChartPoint>,
    ) -> Result<(), Unsupported> {
        for p in &self.equiv_factors {
            if !p.is_zero() {
                critical.extend(roots_of(p)?);
                chart_points.extend(m2_sign_chart::poly_points(p, false)?);
            }
        }
        for p in self
            .pos_polys
            .iter()
            .chain(&self.nonneg_polys)
            .chain(&self.neq_polys)
        {
            if !p.is_zero() {
                critical.extend(roots_of(p)?);
                chart_points.extend(m2_sign_chart::poly_points(p, true)?);
            }
        }
        Ok(())
    }

    pub(super) fn combined_equiv(&self) -> Result<Option<UniPoly>, Unsupported> {
        let mut acc = UniPoly::from_coeffs(vec![Rat::one()])?;
        for f in &self.equiv_factors {
            acc = acc.checked_mul(f)?;
            if acc.degree().unwrap_or(0) > MAX_DEG {
                return Ok(None);
            }
        }
        Ok(Some(acc))
    }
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

/// Solves reducible-base log-sum and squared/abs log inequalities.
pub(super) fn solve_log_rationalized(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq || !has_var_log(problem, var) {
        return Ok(None);
    }
    let Some(plan) = build_plan(op, left, right, var)? else {
        return Ok(None);
    };
    let (mut critical, mut chart_points) = (Vec::new(), Vec::new());
    plan.collect_points(&mut critical, &mut chart_points)?;
    let critical = sorted_roots(critical)?;
    let intervals = intervals_from_checks(&critical, |s| plan.holds_at(s), |r| plan.holds_at(r))?;
    let chart_guards = plan.guards.clone();
    let mut result = finish(current, var, intervals, plan.guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

pub(super) fn build_plan(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    if let Some(p) = try_squared_or_abs_log(op, left, right, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = try_squared_or_abs_log(op.converse(), right, left, var)? {
        return Ok(Some(p));
    }
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some(sub) = rationalize_log_sum(&diff, var)? else {
        return Ok(None);
    };
    Ok(
        (sub.sign_poly.degree().unwrap_or(0) <= MAX_DEG).then_some(RationalizedIneq {
            op,
            equiv_factors: vec![sub.sign_poly],
            pos_polys: sub.pos_polys,
            nonneg_polys: sub.nonneg_polys,
            neq_polys: sub.neq_polys,
            guards: sub.guards,
        }),
    )
}

fn empty_plan(op: RelOp) -> RationalizedIneq {
    RationalizedIneq {
        op,
        equiv_factors: Vec::new(),
        pos_polys: Vec::new(),
        nonneg_polys: Vec::new(),
        neq_polys: Vec::new(),
        guards: Vec::new(),
    }
}

fn absorb_factor(plan: &mut RationalizedIneq, sub: FactorSign) {
    plan.equiv_factors.push(sub.sign_poly);
    for p in sub.pos_polys {
        push_unique(&mut plan.pos_polys, p);
    }
    for p in sub.nonneg_polys {
        push_unique(&mut plan.nonneg_polys, p);
    }
    for p in sub.neq_polys {
        push_unique(&mut plan.neq_polys, p);
    }
    for g in sub.guards {
        push_unique(&mut plan.guards, g);
    }
}

fn try_squared_or_abs_log(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalizedIneq>, Unsupported> {
    let Some(rhs_r) = eval_const_rat(right) else {
        return Ok(None);
    };
    if !rhs_r.is_positive() {
        return Ok(None);
    }
    let (inner, bound) = match left {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => (args[0].clone(), rhs_r),
        Expr::Pow(b, e) if eval_const_rat(e).is_some_and(|k| k == Rat::from_i64(2)) => {
            let Ok(sq) = QuadSurd::from_sqrt_rat(&rhs_r) else {
                return Ok(None);
            };
            if !sq.b().is_zero() {
                return Ok(None);
            }
            (b.as_ref().clone(), sq.a().clone())
        }
        _ => return Ok(None),
    };
    let b_expr = rat_expr(&bound);
    let f1 = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), b_expr.clone()]),
    ]);
    let f2 = Expr::add(vec![inner, b_expr]);
    let mut plan = empty_plan(op);
    for factor in [&f1, &f2] {
        let Some(sub) = rationalize_log_sum(factor, var)? else {
            return Ok(None);
        };
        absorb_factor(&mut plan, sub);
    }
    Ok(Some(plan))
}
