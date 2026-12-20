//! Independent Micro-TCB checkers for algebraic step routes:
//! `EqStepQ`, `IneqStepQ`, `DomainFilterQ`, `PolyOutcomeQ`, `InjectiveStepQ`,
//! and `LinearSysStepQ`.
//!
//! Mirrors `EqEquivCert.lean`, `IneqStepCert.lean`, `DomainFilterCert.lean`,
//! `PolyOutcomeCert.lean`, `InjectiveCert.lean`, and `SystemEquivCert.lean`.

use crate::ode_poly_q::{parse_canonical_poly, poly_add, poly_eval, poly_scale, trim_poly};
use crate::rat::{CertRat, ExactRat};
use crate::row_limit_q::check_matrix_row_step_q;
use crate::schema_types::{CertRelOp, RowOpSpec};
use crate::schema_types2::{EqStepOpSpec, IneqStepOpSpec, InjectiveMapSpec, PolyOutcomeKind};
use crate::{Budget, CertError};

fn check_poly_budget(p: &[CertRat], budget: &Budget) -> Result<(), CertError> {
    if p.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    Ok(())
}

/// Verifies bidirectional polynomial equation step `(lhs, rhs) <-> (lhs_after, rhs_after)`.
pub fn check_eq_step_q(
    op: &EqStepOpSpec,
    lhs: &[CertRat],
    rhs: &[CertRat],
    lhs_after: &[CertRat],
    rhs_after: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_poly_budget(lhs, budget)?;
    check_poly_budget(rhs, budget)?;
    check_poly_budget(lhs_after, budget)?;
    check_poly_budget(rhs_after, budget)?;
    let bits = budget.max_int_bits;
    let (l, r) = (
        parse_canonical_poly(lhs, bits)?,
        parse_canonical_poly(rhs, bits)?,
    );
    let (l2, r2) = (
        parse_canonical_poly(lhs_after, bits)?,
        parse_canonical_poly(rhs_after, bits)?,
    );
    let (exp_l, exp_r) = match op {
        EqStepOpSpec::AddPoly { delta } => {
            check_poly_budget(delta, budget)?;
            let d = parse_canonical_poly(delta, bits)?;
            (poly_add(&l, &d, bits)?, poly_add(&r, &d, bits)?)
        }
        EqStepOpSpec::ScaleConst { factor } => {
            let c = factor.to_exact(bits)?;
            if c.is_zero() {
                return Err(CertError::ConclusionMismatch);
            }
            (poly_scale(&c, &l, bits)?, poly_scale(&c, &r, bits)?)
        }
    };
    if exp_l != l2 || exp_r != r2 {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn flip_rel(op: CertRelOp) -> CertRelOp {
    match op {
        CertRelOp::Lt => CertRelOp::Gt,
        CertRelOp::Le => CertRelOp::Ge,
        CertRelOp::Gt => CertRelOp::Lt,
        CertRelOp::Ge => CertRelOp::Le,
    }
}

/// Verifies bidirectional polynomial inequality step `(rel, lhs, rhs) <-> (rel_after, lhs_after, rhs_after)`.
#[allow(clippy::too_many_arguments)]
pub fn check_ineq_step_q(
    op: &IneqStepOpSpec,
    rel: CertRelOp,
    lhs: &[CertRat],
    rhs: &[CertRat],
    rel_after: CertRelOp,
    lhs_after: &[CertRat],
    rhs_after: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_poly_budget(lhs, budget)?;
    check_poly_budget(rhs, budget)?;
    check_poly_budget(lhs_after, budget)?;
    check_poly_budget(rhs_after, budget)?;
    let bits = budget.max_int_bits;
    let (l, r) = (
        parse_canonical_poly(lhs, bits)?,
        parse_canonical_poly(rhs, bits)?,
    );
    let (l2, r2) = (
        parse_canonical_poly(lhs_after, bits)?,
        parse_canonical_poly(rhs_after, bits)?,
    );
    let (exp_rel, exp_l, exp_r) = match op {
        IneqStepOpSpec::AddPoly { delta } => {
            check_poly_budget(delta, budget)?;
            let d = parse_canonical_poly(delta, bits)?;
            (rel, poly_add(&l, &d, bits)?, poly_add(&r, &d, bits)?)
        }
        IneqStepOpSpec::ScaleConst { factor } => {
            let c = factor.to_exact(bits)?;
            if c.is_zero() {
                return Err(CertError::ConclusionMismatch);
            }
            let next_rel = if c.sign_i8() < 0 { flip_rel(rel) } else { rel };
            (
                next_rel,
                poly_scale(&c, &l, bits)?,
                poly_scale(&c, &r, bits)?,
            )
        }
    };
    if exp_rel != rel_after || exp_l != l2 || exp_r != r2 {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies domain-filter partition `(kept, discarded)` of `candidates` against nonzero `guards`.
pub fn check_domain_filter_q(
    guards: &[Vec<CertRat>],
    candidates: &[CertRat],
    kept: &[CertRat],
    discarded: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let mut parsed_guards = Vec::with_capacity(guards.len());
    for g in guards {
        check_poly_budget(g, budget)?;
        parsed_guards.push(parse_canonical_poly(g, bits)?);
    }
    let parse_vec = |raw: &[CertRat]| -> Result<Vec<ExactRat>, CertError> {
        let mut out = Vec::with_capacity(raw.len());
        for c in raw {
            out.push(c.to_exact(bits)?);
        }
        Ok(out)
    };
    let (cands, keep, disc) = (
        parse_vec(candidates)?,
        parse_vec(kept)?,
        parse_vec(discarded)?,
    );
    if !cands.iter().all(|c| keep.contains(c) || disc.contains(c)) {
        return Err(CertError::ConclusionMismatch);
    }
    if !keep.iter().all(|k| cands.contains(k) && !disc.contains(k))
        || !disc.iter().all(|d| cands.contains(d) && !keep.contains(d))
    {
        return Err(CertError::ConclusionMismatch);
    }
    for r in &keep {
        for g in &parsed_guards {
            if poly_eval(g, r, bits)?.is_zero() {
                return Err(CertError::ConclusionMismatch);
            }
        }
    }
    for r in &disc {
        let mut violated = false;
        for g in &parsed_guards {
            if poly_eval(g, r, bits)?.is_zero() {
                violated = true;
                break;
            }
        }
        if !violated {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

/// Verifies degenerate polynomial equation `lhs(x) = rhs(x)` as `Identity` or `NoSolution`.
pub fn check_poly_outcome_q(
    lhs: &[CertRat],
    rhs: &[CertRat],
    kind: PolyOutcomeKind,
    budget: &Budget,
) -> Result<(), CertError> {
    check_poly_budget(lhs, budget)?;
    check_poly_budget(rhs, budget)?;
    let bits = budget.max_int_bits;
    let l = parse_canonical_poly(lhs, bits)?;
    let r = parse_canonical_poly(rhs, bits)?;
    let neg_one = CertRat::from_int(-1).to_exact(bits)?;
    let diff = trim_poly(poly_add(&l, &poly_scale(&neg_one, &r, bits)?, bits)?);
    let ok = match kind {
        PolyOutcomeKind::Identity => diff.is_empty(),
        PolyOutcomeKind::NoSolution => diff.len() == 1 && !diff[0].is_zero(),
    };
    if !ok {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies injective map application `(lhs, rhs) -> (f(lhs), f(rhs))` over `Q`.
pub fn check_injective_step_q(
    map: &InjectiveMapSpec,
    lhs: &CertRat,
    rhs: &CertRat,
    f_lhs: &CertRat,
    f_rhs: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let (x, y) = (lhs.to_exact(bits)?, rhs.to_exact(bits)?);
    let (fx, fy) = (f_lhs.to_exact(bits)?, f_rhs.to_exact(bits)?);
    let eval_map = |v: &ExactRat| -> Result<ExactRat, CertError> {
        match map {
            InjectiveMapSpec::Affine { a, b } => {
                let a_ex = a.to_exact(bits)?;
                if a_ex.is_zero() {
                    return Err(CertError::ConclusionMismatch);
                }
                let b_ex = b.to_exact(bits)?;
                a_ex.checked_mul(v, bits)?.checked_add(&b_ex, bits)
            }
            InjectiveMapSpec::Cube => v.checked_mul(v, bits)?.checked_mul(v, bits),
        }
    };
    if eval_map(&x)? != fx || eval_map(&y)? != fy {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies linear-system equivalence step `[A | b] -> [A' | b']` under invertible `op_spec`.
pub fn check_linear_sys_step_q(
    op_spec: &RowOpSpec,
    a_before: &[Vec<CertRat>],
    b_before: &[CertRat],
    a_after: &[Vec<CertRat>],
    b_after: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_matrix_row_step_q(a_before, op_spec, a_after, budget)?;
    let m = a_before.len();
    if b_before.len() != m || b_after.len() != m {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let bits = budget.max_int_bits;
    let mut expected_b = Vec::with_capacity(m);
    for cell in b_before {
        expected_b.push(cell.to_exact(bits)?);
    }
    let mut claimed_b = Vec::with_capacity(m);
    for cell in b_after {
        claimed_b.push(cell.to_exact(bits)?);
    }
    match op_spec {
        RowOpSpec::Swap { r1, r2 } => expected_b.swap(*r1, *r2),
        RowOpSpec::Scale { row, factor } => {
            let c = factor.to_exact(bits)?;
            expected_b[*row] = c.checked_mul(&expected_b[*row], bits)?;
        }
        RowOpSpec::AddMul { src, dst, factor } => {
            let k = factor.to_exact(bits)?;
            let prod = k.checked_mul(&expected_b[*src], bits)?;
            expected_b[*dst] = expected_b[*dst].checked_add(&prod, bits)?;
        }
    }
    if expected_b != claimed_b {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
