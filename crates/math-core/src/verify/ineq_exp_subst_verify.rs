//! Independent TCB verification for exponential substitution and log-exponent inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::opaque_diff_is_zero;
use super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, flatten_scaled, rat_expr, rat_prime_vec, vec_ratio,
};
use super::ineq_exp_subst_parse::{PrimeVec, has_var_exp, parse_term};
use super::ineq_varbase_verify::{assemble_intervals, intervals_match};
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::sturm;

struct ExpIneqModel {
    op: RelOp,
    equiv: UniPoly,
    pos_polys: Vec<UniPoly>,
    nonneg_polys: Vec<UniPoly>,
    neq_polys: Vec<UniPoly>,
    req_pos: Vec<Expr>,
    req_nonneg: Vec<Expr>,
    req_neq: Vec<Expr>,
}

/// Independently verifies generalized exponential substitution and log-exponent inequalities.
pub(super) fn check_exp_subst_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq || !has_var_exp(ctx.original_problem, var) {
        return None;
    }
    let model = build_model(op, left, right, var)?;
    if !guards_present(ctx, &model) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let expected = build_expected_intervals(&model)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies an empty solution set for exponential substitution inequalities.
pub(crate) fn check_exp_subst_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq || !has_var_exp(problem, var) {
        return false;
    }
    build_model(op, left, right, var)
        .and_then(|m| build_expected_intervals(&m))
        .is_some_and(|ivs| ivs.is_empty())
}

fn guards_present(ctx: &VerificationContext<'_>, m: &ExpIneqModel) -> bool {
    let has = |pred: fn(&Constraint) -> Option<&Expr>, target: &Expr| {
        ctx.active_domain.constraints.iter().any(|c| {
            pred(c).is_some_and(|e| {
                opaque_diff_is_zero(e, target)
                    || opaque_diff_is_zero(e, &Expr::mul(vec![Expr::int(-1), target.clone()]))
                    || e == target
            })
        })
    };
    m.req_pos.iter().all(|t| {
        has(
            |c| match c {
                Constraint::Positive(e) => Some(e),
                _ => None,
            },
            t,
        )
    }) && m.req_nonneg.iter().all(|t| {
        has(
            |c| match c {
                Constraint::NonNegative(e) | Constraint::Positive(e) => Some(e),
                _ => None,
            },
            t,
        )
    }) && m.req_neq.iter().all(|t| {
        has(
            |c| match c {
                Constraint::NonZero(e) => Some(e),
                _ => None,
            },
            t,
        )
    })
}

fn build_model(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<ExpIneqModel> {
    if let Some(m) = try_log_exp(op, left, right, var) {
        return Some(m);
    }
    if let Some(m) = try_log_exp(op.converse(), right, left, var) {
        return Some(m);
    }
    try_two_base(op, left, right, var)
}

fn try_log_exp(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<ExpIneqModel> {
    let Expr::Pow(base, exp) = left else {
        return None;
    };
    if !exp.free_symbols().contains(var) || !right.free_symbols().is_empty() {
        return None;
    }
    let (bp, rp) = (const_base_primes(base)?, const_base_primes(right)?);
    let k = vec_ratio(&rp, &bp)?;
    let b_rat = eval_const_exp_rat(base, 0)?;
    if !b_rat.is_positive() || b_rat.is_one() {
        return None;
    }
    let eff_op = if b_rat > Rat::one() {
        op
    } else {
        op.converse()
    };
    let lm = super::ineq_log_sum_verify::build_model(eff_op, exp, &rat_expr(&k), var)?;
    let equiv = lm.combined_equiv()?;
    Some(ExpIneqModel {
        op: lm.op,
        equiv,
        pos_polys: lm.pos_polys,
        nonneg_polys: lm.nonneg_polys,
        neq_polys: lm.neq_polys,
        req_pos: lm.req_pos,
        req_nonneg: lm.req_nonneg,
        req_neq: lm.req_neq,
    })
}

fn try_two_base(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<ExpIneqModel> {
    let mut raw = Vec::new();
    flatten_scaled(left, &Rat::one(), &mut raw)?;
    flatten_scaled(right, &Rat::from_i64(-1), &mut raw)?;
    let mut map: BTreeMap<PrimeVec, Rat> = BTreeMap::new();
    for (s, term) in raw {
        let mut u = Some(Expr::Symbol(var.clone()));
        let (c, pv) = parse_term(&term, &s, var, &mut u)?;
        let e = map.entry(pv).or_insert_with(Rat::zero);
        *e = e.checked_add(&c).ok()?;
    }
    map.retain(|_, v| !v.is_zero());
    let c00 = (map.len() == 4)
        .then(|| map.get(&BTreeMap::new()).cloned())
        .flatten()?;
    let ne: Vec<_> = map.into_iter().filter(|(k, _)| !k.is_empty()).collect();
    if ne.len() != 3 {
        return None;
    }
    match_two_base(op, &c00, &ne)
}

fn match_two_base(op: RelOp, c00: &Rat, ne: &[(PrimeVec, Rat)]) -> Option<ExpIneqModel> {
    for i in 0..3 {
        let ((pv, c10), (qv, c01), (pqv, c11)) = (&ne[i], &ne[(i + 1) % 3], &ne[(i + 2) % 3]);
        if add_prime_vecs(pv, qv)? != *pqv {
            continue;
        }
        if c11.checked_mul(c00).ok()? != c10.checked_mul(c01).ok()? {
            continue;
        }
        let p1 = factor_lin(c11, c01, pv)?;
        let p2 = factor_lin(c11, c10, qv)?;
        let mut equiv = p1.checked_mul(&p2).ok()?;
        if c11.is_negative() {
            equiv = equiv
                .checked_mul(&UniPoly::constant(Rat::from_i64(-1)))
                .ok()?;
        }
        return Some(ExpIneqModel {
            op,
            equiv,
            pos_polys: Vec::new(),
            nonneg_polys: Vec::new(),
            neq_polys: Vec::new(),
            req_pos: Vec::new(),
            req_nonneg: Vec::new(),
            req_neq: Vec::new(),
        });
    }
    None
}

fn add_prime_vecs(a: &PrimeVec, b: &PrimeVec) -> Option<PrimeVec> {
    let mut sum = a.clone();
    for (&pr, e) in b {
        let next = sum
            .get(&pr)
            .cloned()
            .unwrap_or_else(Rat::zero)
            .checked_add(e)
            .ok()?;
        if next.is_zero() {
            sum.remove(&pr);
        } else {
            sum.insert(pr, next);
        }
    }
    Some(sum)
}

fn factor_lin(a: &Rat, b: &Rat, base_vec: &PrimeVec) -> Option<UniPoly> {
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

fn build_expected_intervals(model: &ExpIneqModel) -> Option<Vec<Interval>> {
    let mut crit = roots_of(&model.equiv)?;
    if sturm::real_root_count(&model.equiv) != Ok(crit.len()) {
        return None;
    }
    for p in model
        .pos_polys
        .iter()
        .chain(&model.nonneg_polys)
        .chain(&model.neq_polys)
    {
        let rs = roots_of(p)?;
        if sturm::real_root_count(p) != Ok(rs.len()) {
            return None;
        }
        crit.extend(rs);
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let cell_ok: Vec<bool> = samples
        .iter()
        .map(|pt| model_holds(model, pt))
        .collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical
        .iter()
        .map(|pt| model_holds(model, pt))
        .collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}

fn model_holds(model: &ExpIneqModel, pt: &QuadSurd) -> Option<bool> {
    for p in &model.pos_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? != Ordering::Greater {
            return Some(false);
        }
    }
    for p in &model.nonneg_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
    }
    for p in &model.neq_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
            return Some(false);
        }
    }
    let s = model.equiv.eval_surd(pt).ok()?.sign_real().ok()?;
    Some(match model.op {
        RelOp::Lt => s == Ordering::Less,
        RelOp::Le => s != Ordering::Greater,
        RelOp::Gt => s == Ordering::Greater,
        RelOp::Ge => s != Ordering::Less,
        RelOp::Neq => s != Ordering::Equal,
        RelOp::Eq => s == Ordering::Equal,
    })
}
