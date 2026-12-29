//! Exponential log-exponent and two-base factorable inequality solver via exact rationalization:
//! 1. `B^{E(x)} op C` (`C = B^k`, `E(x)` logarithmic sum/product -> delegates to `ineq_log_sum`).
//! 2. Two-base factorable sums `c11*(pq)^x + c10*p^x + c01*q^x + c00 op 0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{
    const_base_primes, eval_const_rat, has_var_exp, rat_prime_vec, vec_ratio,
};
use super::ineq_exp_subst_parse::{PrimeVec, flatten_signed, parse_simple_x_exp};
use super::ineq_extra::{finish, intervals_from_checks, relation, roots_of, sorted_roots};
use super::kernels::KernelOutcome;
use super::m2_sign_chart::{self, ChartPoint};
use super::poly_extract::{num_error, rat_expr};

struct ExpIneqPlan {
    op: RelOp,
    equiv: UniPoly,
    pos_polys: Vec<UniPoly>,
    nonneg_polys: Vec<UniPoly>,
    neq_polys: Vec<UniPoly>,
    guards: Vec<Constraint>,
}

/// Solves generalized exponential substitution and log-exponent inequalities.
pub(super) fn solve_exp_subst(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq || !has_var_exp(problem, var) {
        return Ok(None);
    }
    let Some(plan) = build_exp_plan(op, left, right, var)? else {
        return Ok(None);
    };
    finish_exp_plan(current, problem, op, plan, var)
}

fn finish_exp_plan(
    current: &Expr,
    problem: &Expr,
    op: RelOp,
    plan: ExpIneqPlan,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let mut critical = roots_of(&plan.equiv)?;
    let mut chart_points: Vec<ChartPoint> = m2_sign_chart::poly_points(&plan.equiv, false)?;
    for p in plan
        .pos_polys
        .iter()
        .chain(&plan.nonneg_polys)
        .chain(&plan.neq_polys)
    {
        critical.extend(roots_of(p)?);
        chart_points.extend(m2_sign_chart::poly_points(p, true)?);
    }
    let critical = sorted_roots(critical)?;
    let intervals = intervals_from_checks(
        &critical,
        |s| Ok(in_domain(&plan, s)? && plan.op.accepts(plan.equiv.eval_surd(s)?.sign_real()?)),
        |r| Ok(in_domain(&plan, r)? && plan.op.accepts(plan.equiv.eval_surd(r)?.sign_real()?)),
    )?;
    let chart_guards = plan.guards.clone();
    let mut result = finish(current, var, intervals, plan.guards)?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &chart_guards)
}

fn in_domain(plan: &ExpIneqPlan, pt: &QuadSurd) -> Result<bool, Unsupported> {
    for p in &plan.pos_polys {
        if p.eval_surd(pt)?.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
    }
    for p in &plan.nonneg_polys {
        if p.eval_surd(pt)?.sign_real()? == Ordering::Less {
            return Ok(false);
        }
    }
    for p in &plan.neq_polys {
        if p.eval_surd(pt)?.sign_real()? == Ordering::Equal {
            return Ok(false);
        }
    }
    Ok(true)
}

fn build_exp_plan(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<ExpIneqPlan>, Unsupported> {
    if let Some(p) = try_log_exponent(op, left, right, var)? {
        return Ok(Some(p));
    }
    if let Some(p) = try_log_exponent(op.converse(), right, left, var)? {
        return Ok(Some(p));
    }
    try_two_base_factored(op, left, right, var)
}

fn try_log_exponent(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<ExpIneqPlan>, Unsupported> {
    let Expr::Pow(base, exp) = left else {
        return Ok(None);
    };
    if !exp.free_symbols().contains(var) || !right.free_symbols().is_empty() {
        return Ok(None);
    }
    let (Some(bp), Some(rp)) = (const_base_primes(base), const_base_primes(right)) else {
        return Ok(None);
    };
    let Some(k) = vec_ratio(&rp, &bp) else {
        return Ok(None);
    };
    let Some(b_rat) = eval_const_rat(base) else {
        return Ok(None);
    };
    if !b_rat.is_positive() || b_rat.is_one() {
        return Ok(None);
    }
    let eff_op = if b_rat > Rat::one() {
        op
    } else {
        op.converse()
    };
    let k_expr = rat_expr(&k);
    let Some(log_plan) = super::ineq_log_sum::build_plan(eff_op, exp, &k_expr, var)? else {
        return Ok(None);
    };
    let Some(equiv) = log_plan.combined_equiv()? else {
        return Ok(None);
    };
    Ok(Some(ExpIneqPlan {
        op: log_plan.op,
        equiv,
        pos_polys: log_plan.pos_polys,
        nonneg_polys: log_plan.nonneg_polys,
        neq_polys: log_plan.neq_polys,
        guards: log_plan.guards,
    }))
}

fn try_two_base_factored(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<ExpIneqPlan>, Unsupported> {
    let mut raw = Vec::new();
    flatten_signed(left, &Rat::one(), &mut raw)?;
    flatten_signed(right, &Rat::from_i64(-1), &mut raw)?;
    let mut map: BTreeMap<PrimeVec, Rat> = BTreeMap::new();
    for (s, term) in raw {
        let Some((c, pv)) = parse_simple_x_exp(&term, &s, var) else {
            return Ok(None);
        };
        let entry = map.entry(pv).or_insert_with(Rat::zero);
        *entry = entry.checked_add(&c).map_err(num_error)?;
    }
    map.retain(|_, v| !v.is_zero());
    let Some(c00) = (map.len() == 4)
        .then(|| map.get(&BTreeMap::new()).cloned())
        .flatten()
    else {
        return Ok(None);
    };
    let non_empty: Vec<_> = map.into_iter().filter(|(k, _)| !k.is_empty()).collect();
    if non_empty.len() != 3 {
        return Ok(None);
    }
    match_two_base_product(op, &c00, &non_empty)
}

fn match_two_base_product(
    op: RelOp,
    c00: &Rat,
    ne: &[(PrimeVec, Rat)],
) -> Result<Option<ExpIneqPlan>, Unsupported> {
    for i in 0..3 {
        let ((p_vec, c10), (q_vec, c01), (pq_vec, c11)) =
            (&ne[i], &ne[(i + 1) % 3], &ne[(i + 2) % 3]);
        if add_prime_vecs(p_vec, q_vec)? != *pq_vec {
            continue;
        }
        if c11.checked_mul(c00).map_err(num_error)? != c10.checked_mul(c01).map_err(num_error)? {
            continue;
        }
        let (Some(p1), Some(p2)) = (
            factor_linear_exp(c11, c01, p_vec),
            factor_linear_exp(c11, c10, q_vec),
        ) else {
            return Ok(None);
        };
        let mut equiv = p1.checked_mul(&p2)?;
        if c11.is_negative() {
            equiv = equiv.checked_mul(&UniPoly::constant(Rat::from_i64(-1)))?;
        }
        return Ok(Some(ExpIneqPlan {
            op,
            equiv,
            pos_polys: Vec::new(),
            nonneg_polys: Vec::new(),
            neq_polys: Vec::new(),
            guards: Vec::new(),
        }));
    }
    Ok(None)
}

fn add_prime_vecs(a: &PrimeVec, b: &PrimeVec) -> Result<PrimeVec, Unsupported> {
    let mut sum = a.clone();
    for (&pr, e) in b {
        let next = sum
            .get(&pr)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(e)
            .map_err(num_error)?;
        if next.is_zero() {
            sum.remove(&pr);
        } else {
            sum.insert(pr, next);
        }
    }
    Ok(sum)
}

fn factor_linear_exp(a: &Rat, b: &Rat, base_vec: &PrimeVec) -> Option<UniPoly> {
    let target = b.neg_val().checked_div(a).ok()?;
    let inc = match crate::num::power_product::compare_to_one(base_vec)? {
        core::cmp::Ordering::Equal => return None,
        core::cmp::Ordering::Less => false,
        core::cmp::Ordering::Greater => true,
    };
    let lead = if a.is_positive() {
        Rat::one()
    } else {
        Rat::from_i64(-1)
    };
    if !target.is_positive() {
        return UniPoly::from_coeffs(vec![lead]).ok();
    }
    let k = vec_ratio(&rat_prime_vec(&target)?, base_vec)?;
    let lin = if inc {
        UniPoly::from_coeffs(vec![k.neg_val(), Rat::one()]).ok()?
    } else {
        UniPoly::from_coeffs(vec![k, Rat::from_i64(-1)]).ok()?
    };
    lin.checked_mul(&UniPoly::constant(lead)).ok()
}
