//! Independent TCB verification for two-base factorable exponential inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{flatten_scaled, rat_prime_vec, vec_ratio};
use super::ineq_exp_subst_parse::{PrimeVec, has_var_exp, parse_term};
use super::ineq_interval_util::{assemble_intervals, intervals_match};
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::sturm;

/// Independently verifies two-base factorable exponential inequalities.
pub(super) fn check_exp_subst_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq || !has_var_exp(ctx.original_problem, var) {
        return None;
    }
    let equiv = try_two_base(left, right, var)?;
    let expected = build_expected_intervals(op, &equiv)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies an empty solution set for two-base factorable exponential inequalities.
pub(crate) fn check_exp_subst_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq || !has_var_exp(problem, var) {
        return false;
    }
    try_two_base(left, right, var)
        .and_then(|equiv| build_expected_intervals(op, &equiv))
        .is_some_and(|ivs| ivs.is_empty())
}

fn try_two_base(left: &Expr, right: &Expr, var: &SymbolId) -> Option<UniPoly> {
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
    match_two_base(&c00, &ne)
}

fn match_two_base(c00: &Rat, ne: &[(PrimeVec, Rat)]) -> Option<UniPoly> {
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
        return Some(equiv);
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
        Ordering::Equal => return None,
        Ordering::Less => false,
        Ordering::Greater => true,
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

fn build_expected_intervals(op: RelOp, equiv: &UniPoly) -> Option<Vec<Interval>> {
    let crit = roots_of(equiv)?;
    if sturm::real_root_count(equiv) != Ok(crit.len()) {
        return None;
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let holds = |pt: &crate::canon::surd::QuadSurd| -> Option<bool> {
        let s = equiv.eval_surd(pt).ok()?.sign_real().ok()?;
        Some(op.accepts(s))
    };
    let cell_ok: Vec<bool> = samples.iter().map(holds).collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical.iter().map(holds).collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}
