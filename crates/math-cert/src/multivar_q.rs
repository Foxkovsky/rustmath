//! Independent Micro-TCB checkers for multivariate gradient (`GradPartialQ`),
//! bivariate implicit differentiation (`ImplicitDerivQ`), and exact rational
//! unit-circle trigonometry (`TrigCircleQ`).
//!
//! Mirrors `formal/lean/MultivarDerivCert.lean`, `formal/lean/ImplicitDerivCert.lean`,
//! and `formal/lean/TrigCircleCert.lean`.

use crate::rat::{CertRat, ExactRat};
use crate::schema_types::{MvTerm, TrigCircleOp};
use crate::{Budget, CertError};

pub(crate) struct ExactMvTerm {
    pub(crate) coeff: ExactRat,
    pub(crate) exps: Vec<u32>,
}

pub(crate) fn parse_mv_poly(
    arity: usize,
    terms: &[MvTerm],
    budget: &Budget,
) -> Result<Vec<ExactMvTerm>, CertError> {
    if arity == 0 || arity > budget.max_degree {
        return Err(CertError::BudgetExceeded("arity"));
    }
    if terms.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let mut out = Vec::with_capacity(terms.len());
    for t in terms {
        if t.exps.len() != arity {
            return Err(CertError::ProblemConclusionMismatch);
        }
        if t.exps.iter().any(|&e| e > budget.max_exponent) {
            return Err(CertError::BudgetExceeded("exponent"));
        }
        out.push(ExactMvTerm {
            coeff: t.coeff.to_exact(budget.max_int_bits)?,
            exps: t.exps.clone(),
        });
    }
    Ok(out)
}

fn mv_partial(
    terms: &[ExactMvTerm],
    var_idx: usize,
    bits: u64,
) -> Result<Vec<ExactMvTerm>, CertError> {
    let mut out = Vec::with_capacity(terms.len());
    for t in terms {
        let Some(&exp) = t.exps.get(var_idx) else {
            return Err(CertError::ProblemConclusionMismatch);
        };
        if exp == 0 {
            continue;
        }
        let exp_rat = CertRat::from_int(i64::from(exp)).to_exact(bits)?;
        let coeff = t.coeff.checked_mul(&exp_rat, bits)?;
        let mut exps = t.exps.clone();
        if let Some(slot) = exps.get_mut(var_idx) {
            *slot = exp - 1;
        }
        out.push(ExactMvTerm { coeff, exps });
    }
    Ok(out)
}

fn exact_rat_pow(base: &ExactRat, exp: u32, bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base, bits)?;
    }
    Ok(acc)
}

pub(crate) fn mv_eval(
    terms: &[ExactMvTerm],
    pt: &[ExactRat],
    bits: u64,
) -> Result<ExactRat, CertError> {
    let mut total = ExactRat::zero();
    for t in terms {
        let mut prod = t.coeff.clone();
        for (&exp, val) in t.exps.iter().zip(pt.iter()) {
            let p = exact_rat_pow(val, exp, bits)?;
            prod = prod.checked_mul(&p, bits)?;
        }
        total = total.checked_add(&prod, bits)?;
    }
    Ok(total)
}

fn mv_polys_equal(lhs: &[ExactMvTerm], rhs: &[ExactMvTerm]) -> bool {
    lhs.len() == rhs.len()
        && lhs
            .iter()
            .zip(rhs.iter())
            .all(|(a, b)| a.coeff == b.coeff && a.exps == b.exps)
}

/// Verifies `partials[i] == dP/dx_i` for every coordinate `i < arity`.
pub fn check_gradient_q(
    arity: usize,
    terms: &[MvTerm],
    partials: &[Vec<MvTerm>],
    budget: &Budget,
) -> Result<(), CertError> {
    let poly = parse_mv_poly(arity, terms, budget)?;
    if partials.len() != arity {
        return Err(CertError::ProblemConclusionMismatch);
    }
    for (idx, claimed_raw) in partials.iter().enumerate() {
        let claimed = parse_mv_poly(arity, claimed_raw, budget)?;
        let expected = mv_partial(&poly, idx, budget.max_int_bits)?;
        if !mv_polys_equal(&claimed, &expected) {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

/// Verifies `F(x0, y0) = 0`, `F_y(x0, y0) != 0`, and `F_x(x0, y0) + F_y(x0, y0) * slope = 0`.
pub fn check_implicit_deriv_q(
    terms: &[MvTerm],
    x0: &CertRat,
    y0: &CertRat,
    slope: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let f = parse_mv_poly(2, terms, budget)?;
    let x0_ex = x0.to_exact(bits)?;
    let y0_ex = y0.to_exact(bits)?;
    let slope_ex = slope.to_exact(bits)?;
    let pt = [x0_ex, y0_ex];

    if !mv_eval(&f, &pt, bits)?.is_zero() {
        return Err(CertError::ConclusionMismatch);
    }
    let fx = mv_eval(&mv_partial(&f, 0, bits)?, &pt, bits)?;
    let fy = mv_eval(&mv_partial(&f, 1, bits)?, &pt, bits)?;
    if fy.is_zero() {
        return Err(CertError::ConclusionMismatch);
    }
    let prod = fy.checked_mul(&slope_ex, bits)?;
    if !fx.checked_add(&prod, bits)?.is_zero() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn check_unit_circle(c: &ExactRat, s: &ExactRat, bits: u64) -> Result<(), CertError> {
    let c2 = c.checked_mul(c, bits)?;
    let s2 = s.checked_mul(s, bits)?;
    let sum = c2.checked_add(&s2, bits)?;
    if sum != ExactRat::one() {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies exact rational unit-circle double-angle or angle-addition identity.
pub fn check_trig_circle_q(
    op_kind: TrigCircleOp,
    first: (&CertRat, &CertRat),
    second: Option<(&CertRat, &CertRat)>,
    cos_out: &CertRat,
    sin_out: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    let bits = budget.max_int_bits;
    let c1 = first.0.to_exact(bits)?;
    let s1 = first.1.to_exact(bits)?;
    let co = cos_out.to_exact(bits)?;
    let so = sin_out.to_exact(bits)?;
    check_unit_circle(&c1, &s1, bits)?;

    let (exp_c, exp_s) = match op_kind {
        TrigCircleOp::DoubleAngle => {
            if second.is_some() {
                return Err(CertError::ProblemConclusionMismatch);
            }
            let c1_sq = c1.checked_mul(&c1, bits)?;
            let s1_sq = s1.checked_mul(&s1, bits)?;
            let two = CertRat::from_int(2).to_exact(bits)?;
            let c2 = c1_sq.checked_sub(&s1_sq, bits)?;
            let s2 = two.checked_mul(&c1.checked_mul(&s1, bits)?, bits)?;
            (c2, s2)
        }
        TrigCircleOp::AngleAdd => {
            let Some((c2_raw, s2_raw)) = second else {
                return Err(CertError::ProblemConclusionMismatch);
            };
            let c2 = c2_raw.to_exact(bits)?;
            let s2 = s2_raw.to_exact(bits)?;
            check_unit_circle(&c2, &s2, bits)?;
            let cc = c1.checked_mul(&c2, bits)?;
            let ss = s1.checked_mul(&s2, bits)?;
            let sc = s1.checked_mul(&c2, bits)?;
            let cs = c1.checked_mul(&s2, bits)?;
            (cc.checked_sub(&ss, bits)?, sc.checked_add(&cs, bits)?)
        }
    };
    if co != exp_c || so != exp_s {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
