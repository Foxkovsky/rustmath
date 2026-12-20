//! Independent Micro-TCB checker for constant-coefficient linear ODE polynomial solutions over `Q[x]`.
//!
//! Mirrors `formal/lean/OdePolyCert.lean`:
//! Verifies `a2 * y''(x) + a1 * y'(x) + a0 * y(x) = forcing(x)` for all `x in Q`
//! and optional exact initial condition `y(x0) = y0`.

use crate::rat::{CertRat, ExactRat};
use crate::{Budget, CertError};

/// Verifies `a2 * y'' + a1 * y' + a0 * y = forcing` in `Q[x]` and optional `y(x0) = y0`.
pub fn check_ode_poly_q(
    a2: &CertRat,
    a1: &CertRat,
    a0: &CertRat,
    forcing: &[CertRat],
    solution: &[CertRat],
    ic: Option<(&CertRat, &CertRat)>,
    budget: &Budget,
) -> Result<(), CertError> {
    if forcing.len() > budget.max_degree + 1 || solution.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let bits = budget.max_int_bits;
    let c2 = a2.to_exact(bits)?;
    let c1 = a1.to_exact(bits)?;
    let c0 = a0.to_exact(bits)?;
    let f = parse_canonical_poly(forcing, bits)?;
    let y = parse_canonical_poly(solution, bits)?;

    let dy = poly_deriv(&y, bits)?;
    let d2y = poly_deriv(&dy, bits)?;
    let t2 = poly_scale(&c2, &d2y, bits)?;
    let t1 = poly_scale(&c1, &dy, bits)?;
    let t0 = poly_scale(&c0, &y, bits)?;
    let lhs = poly_add(&poly_add(&t2, &t1, bits)?, &t0, bits)?;
    if lhs != f {
        return Err(CertError::ConclusionMismatch);
    }

    if let Some((x0_rat, y0_rat)) = ic {
        let x0 = x0_rat.to_exact(bits)?;
        let y0 = y0_rat.to_exact(bits)?;
        let val = poly_eval(&y, &x0, bits)?;
        if val != y0 {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

pub(crate) fn parse_canonical_poly(raw: &[CertRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    let mut out = Vec::with_capacity(raw.len());
    for c in raw {
        out.push(c.to_exact(bits)?);
    }
    if out.last().is_some_and(ExactRat::is_zero) {
        return Err(CertError::NonCanonicalWitness);
    }
    Ok(out)
}

pub(crate) fn trim_poly(mut p: Vec<ExactRat>) -> Vec<ExactRat> {
    while p.last().is_some_and(ExactRat::is_zero) {
        p.pop();
    }
    p
}

pub(crate) fn poly_deriv(p: &[ExactRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (idx, coeff) in p.iter().enumerate().skip(1) {
        let k = i64::try_from(idx).map_err(|_| CertError::BudgetExceeded("degree"))?;
        let k_rat = CertRat::from_int(k).to_exact(bits)?;
        out.push(coeff.checked_mul(&k_rat, bits)?);
    }
    Ok(trim_poly(out))
}

pub(crate) fn poly_scale(
    c: &ExactRat,
    p: &[ExactRat],
    bits: u64,
) -> Result<Vec<ExactRat>, CertError> {
    if c.is_zero() || p.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len());
    for coeff in p {
        out.push(c.checked_mul(coeff, bits)?);
    }
    Ok(trim_poly(out))
}

pub(crate) fn poly_add(
    a: &[ExactRat],
    b: &[ExactRat],
    bits: u64,
) -> Result<Vec<ExactRat>, CertError> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let x = a.get(i).cloned().unwrap_or_else(ExactRat::zero);
        let y = b.get(i).cloned().unwrap_or_else(ExactRat::zero);
        out.push(x.checked_add(&y, bits)?);
    }
    Ok(trim_poly(out))
}

pub(crate) fn poly_eval(p: &[ExactRat], x: &ExactRat, bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for coeff in p.iter().rev() {
        acc = acc.checked_mul(x, bits)?.checked_add(coeff, bits)?;
    }
    Ok(acc)
}
