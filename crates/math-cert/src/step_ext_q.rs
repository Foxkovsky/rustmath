//! Independent Micro-TCB checkers for the remaining obligation routes:
//! `ImplicationStepQ`, `TrigEqBoundQ` (equations & inequalities), `LimitStepQ`,
//! and `SubstCheckQ`.
//!
//! Mirrors `ImplicationCert.lean`, `TrigEqBoundCert.lean`, `LimitStepCert.lean`,
//! and `SubstCert.lean`.

use crate::ode_poly_q::{parse_canonical_poly, poly_deriv, poly_eval};
use crate::rat::{CertRat, ExactRat};
use crate::schema_types2::ImplicationOpSpec;
use crate::step_calc_q::poly_mul_exact;
use crate::{Budget, CertError};

fn check_deg(p: &[CertRat], budget: &Budget) -> Result<(), CertError> {
    if p.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    Ok(())
}

/// Verifies a forward-implication step (squaring or polynomial multiplication).
pub fn check_implication_step_q(
    op: &ImplicationOpSpec,
    lhs_raw: &[CertRat],
    rhs_raw: &[CertRat],
    lhs_after_raw: &[CertRat],
    rhs_after_raw: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(lhs_raw, budget)?;
    check_deg(rhs_raw, budget)?;
    check_deg(lhs_after_raw, budget)?;
    check_deg(rhs_after_raw, budget)?;
    let bits = budget.max_int_bits;
    let l = parse_canonical_poly(lhs_raw, bits)?;
    let r = parse_canonical_poly(rhs_raw, bits)?;
    let l2 = parse_canonical_poly(lhs_after_raw, bits)?;
    let r2 = parse_canonical_poly(rhs_after_raw, bits)?;
    let (exp_l, exp_r) = match op {
        ImplicationOpSpec::SquareBothSides => (
            poly_mul_exact(&l, &l, budget)?,
            poly_mul_exact(&r, &r, budget)?,
        ),
        ImplicationOpSpec::MultiplyPoly { factor } => {
            check_deg(factor, budget)?;
            let d = parse_canonical_poly(factor, bits)?;
            (
                poly_mul_exact(&d, &l, budget)?,
                poly_mul_exact(&d, &r, budget)?,
            )
        }
    };
    if exp_l != l2 || exp_r != r2 {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn on_unit_circle(c: &ExactRat, s: &ExactRat, bits: u64) -> Result<bool, CertError> {
    let sum = c
        .checked_mul(c, bits)?
        .checked_add(&s.checked_mul(s, bits)?, bits)?;
    Ok(sum == ExactRat::one())
}

/// Verifies unit-circle cosine equation `cos(theta) = target` (`|target| > 1` => no solution,
/// or explicit unit-circle witness `(c, s)` with `c == target`).
pub fn check_trig_cos_eq_q(
    target_raw: &CertRat,
    witness: Option<(&CertRat, &CertRat)>,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let target = target_raw.to_exact(bits)?;
    let one = ExactRat::one();
    let neg_one = CertRat::from_int(-1).to_exact(bits)?;
    match witness {
        None => {
            let outside = target.cmp_exact(&one) == core::cmp::Ordering::Greater
                || target.cmp_exact(&neg_one) == core::cmp::Ordering::Less;
            if !outside {
                return Err(CertError::ConclusionMismatch);
            }
            Ok(())
        }
        Some((c_raw, s_raw)) => {
            let c = c_raw.to_exact(bits)?;
            let s = s_raw.to_exact(bits)?;
            if !on_unit_circle(&c, &s, bits)? || c != target {
                return Err(CertError::ConclusionMismatch);
            }
            Ok(())
        }
    }
}

/// Verifies unit-circle cosine inequality `cos(theta) >= bound`.
pub fn check_trig_cos_ge_q(
    bound_raw: &CertRat,
    always_holds: bool,
    witness: Option<(&CertRat, &CertRat)>,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let bound = bound_raw.to_exact(bits)?;
    let one = ExactRat::one();
    let neg_one = CertRat::from_int(-1).to_exact(bits)?;
    match witness {
        None => {
            let ok = if always_holds {
                bound.cmp_exact(&neg_one) != core::cmp::Ordering::Greater
            } else {
                bound.cmp_exact(&one) == core::cmp::Ordering::Greater
            };
            if !ok {
                return Err(CertError::ConclusionMismatch);
            }
            Ok(())
        }
        Some((c_raw, s_raw)) => {
            if always_holds {
                return Err(CertError::ProblemConclusionMismatch);
            }
            let c = c_raw.to_exact(bits)?;
            let s = s_raw.to_exact(bits)?;
            if !on_unit_circle(&c, &s, bits)? || c.cmp_exact(&bound) == core::cmp::Ordering::Less {
                return Err(CertError::ConclusionMismatch);
            }
            Ok(())
        }
    }
}

/// Verifies polynomial L'Hopital `0/0` limit step at `x0` certifying `lim = N'(x0) / D'(x0)`.
#[allow(clippy::too_many_arguments)]
pub fn check_limit_lhopital_step_q(
    num_raw: &[CertRat],
    den_raw: &[CertRat],
    q_raw: &[CertRat],
    r_raw: &[CertRat],
    x0_raw: &CertRat,
    limit_raw: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(num_raw, budget)?;
    check_deg(den_raw, budget)?;
    check_deg(q_raw, budget)?;
    check_deg(r_raw, budget)?;
    let bits = budget.max_int_bits;
    let n = parse_canonical_poly(num_raw, bits)?;
    let d = parse_canonical_poly(den_raw, bits)?;
    let q = parse_canonical_poly(q_raw, bits)?;
    let r = parse_canonical_poly(r_raw, bits)?;
    let x0 = x0_raw.to_exact(bits)?;
    let lim = limit_raw.to_exact(bits)?;

    if !poly_eval(&n, &x0, bits)?.is_zero() || !poly_eval(&d, &x0, bits)?.is_zero() {
        return Err(CertError::ConclusionMismatch);
    }
    let lin = vec![x0.neg(), ExactRat::one()];
    if poly_mul_exact(&lin, &q, budget)? != n || poly_mul_exact(&lin, &r, budget)? != d {
        return Err(CertError::ConclusionMismatch);
    }
    let dn_at = poly_eval(&poly_deriv(&n, bits)?, &x0, bits)?;
    let dd_at = poly_eval(&poly_deriv(&d, bits)?, &x0, bits)?;
    if dd_at.is_zero()
        || dn_at != poly_eval(&q, &x0, bits)?
        || dd_at != poly_eval(&r, &x0, bits)?
        || dn_at != lim.checked_mul(&dd_at, bits)?
    {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies sound-only rational substitution `lhs(r) == rhs(r)` for every `r` in `roots`.
pub fn check_subst_roots_q(
    lhs_raw: &[CertRat],
    rhs_raw: &[CertRat],
    roots: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(lhs_raw, budget)?;
    check_deg(rhs_raw, budget)?;
    let bits = budget.max_int_bits;
    let l = parse_canonical_poly(lhs_raw, bits)?;
    let r = parse_canonical_poly(rhs_raw, bits)?;
    for root in roots {
        let x = root.to_exact(bits)?;
        if poly_eval(&l, &x, bits)? != poly_eval(&r, &x, bits)? {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}
