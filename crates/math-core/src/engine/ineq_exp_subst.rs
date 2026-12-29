//! Two-base factorable exponential inequality solver via exact rationalization:
//! `c11*(pq)^x + c10*p^x + c01*q^x + c00 op 0`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_common::{has_var_exp, rat_prime_vec, vec_ratio};
use super::ineq_exp_subst_parse::{PrimeVec, flatten_signed, parse_simple_x_exp};
use super::ineq_extra::{finish, intervals_from_checks, relation, roots_of, sorted_roots};
use super::kernels::KernelOutcome;
use super::m2_sign_chart;
use super::poly_extract::num_error;

/// Solves two-base factorable exponential inequalities.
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
    let Some(equiv) = try_two_base_factored(left, right, var)? else {
        return Ok(None);
    };
    let critical = sorted_roots(roots_of(&equiv)?)?;
    let chart_points = m2_sign_chart::poly_points(&equiv, false)?;
    let intervals = intervals_from_checks(
        &critical,
        |s| Ok(op.accepts(equiv.eval_surd(s)?.sign_real()?)),
        |r| Ok(op.accepts(equiv.eval_surd(r)?.sign_real()?)),
    )?;
    let mut result = finish(current, var, intervals, Vec::new())?;
    if let Some(out) = &mut result {
        out.step.args.extend(critical.iter().map(QuadSurd::to_expr));
    }
    m2_sign_chart::attach(result, problem, var, op, chart_points, &[])
}

fn try_two_base_factored(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<UniPoly>, Unsupported> {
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
    match_two_base_product(&c00, &non_empty)
}

fn match_two_base_product(
    c00: &Rat,
    ne: &[(PrimeVec, Rat)],
) -> Result<Option<UniPoly>, Unsupported> {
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
        return Ok(Some(equiv));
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
