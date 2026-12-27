//! Exact coefficient arithmetic shared by declarative checkers.
//! All vectors use ascending degree order, with no trailing zeros.

use crate::{Budget, CertError, ExactRat};

pub fn poly_add(a: &[ExactRat], b: &[ExactRat], max_bits: u64) -> Result<Vec<ExactRat>, CertError> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let x = a.get(i).cloned().unwrap_or_else(ExactRat::zero);
        let y = b.get(i).cloned().unwrap_or_else(ExactRat::zero);
        out.push(x.checked_add(&y, max_bits)?);
    }
    Ok(trim_zeros(out))
}

pub fn poly_sub(a: &[ExactRat], b: &[ExactRat], max_bits: u64) -> Result<Vec<ExactRat>, CertError> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let x = a.get(i).cloned().unwrap_or_else(ExactRat::zero);
        let y = b.get(i).cloned().unwrap_or_else(ExactRat::zero);
        out.push(x.checked_sub(&y, max_bits)?);
    }
    Ok(trim_zeros(out))
}

pub fn poly_mul(
    a: &[ExactRat],
    b: &[ExactRat],
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let degree = (a.len() - 1).saturating_add(b.len() - 1);
    if degree > budget.max_degree {
        return Err(CertError::BudgetExceeded("polynomial_degree"));
    }
    let mut out = vec![ExactRat::zero(); degree + 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if bj.is_zero() {
                continue;
            }
            let prod = ai.checked_mul(bj, budget.max_int_bits)?;
            out[i + j] = out[i + j].checked_add(&prod, budget.max_int_bits)?;
        }
    }
    Ok(trim_zeros(out))
}

pub fn trim_zeros(mut coeffs: Vec<ExactRat>) -> Vec<ExactRat> {
    while coeffs.last().is_some_and(ExactRat::is_zero) {
        coeffs.pop();
    }
    coeffs
}

pub fn poly_deriv(p: &[ExactRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if p.len() <= 1 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (idx, coeff) in p.iter().enumerate().skip(1) {
        let k = i64::try_from(idx).map_err(|_| CertError::BudgetExceeded("degree"))?;
        let k_rat = ExactRat::from_pair(k, 1, bits)?;
        out.push(coeff.checked_mul(&k_rat, bits)?);
    }
    Ok(trim_zeros(out))
}

pub fn poly_scale(c: &ExactRat, p: &[ExactRat], bits: u64) -> Result<Vec<ExactRat>, CertError> {
    if c.is_zero() || p.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(p.len());
    for coeff in p {
        out.push(c.checked_mul(coeff, bits)?);
    }
    Ok(trim_zeros(out))
}

pub fn poly_eval(p: &[ExactRat], x: &ExactRat, bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for coeff in p.iter().rev() {
        acc = acc.checked_mul(x, bits)?.checked_add(coeff, bits)?;
    }
    Ok(acc)
}
