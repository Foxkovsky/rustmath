//! Independent Micro-TCB univariate polynomial identity checker over `Q`.
//!
//! Computes canonical ascending-degree coefficient vectors directly from
//! `CertExpr` without importing or calling any solver, rule, or simplifier.

use std::collections::BTreeSet;

use crate::rat::{CertRat, ExactRat};
use crate::schema::{CertExpr, RootFactor};
use crate::{Budget, CertError};

/// Normalizes a polynomial expression in `var` into a canonical coefficient vector
/// in ascending degree order with no trailing zeros (`[]` represents `0`).
pub fn normalize_poly_q(
    expr: &CertExpr,
    var: &str,
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    let mut nodes = 0usize;
    let raw = eval_poly(expr, var, budget, 0, &mut nodes)?;
    Ok(trim_zeros(raw))
}

/// Checks `lhs == rhs` against an explicit canonical rational coefficient witness.
pub fn check_poly_identity_q(
    lhs: &CertExpr,
    rhs: &CertExpr,
    var: &str,
    witness_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let witness = decode_canonical_witness(witness_coeffs, budget)?;
    let left_vec = normalize_poly_q(lhs, var, budget)?;
    let right_vec = normalize_poly_q(rhs, var, budget)?;
    if left_vec != witness || right_vec != witness {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks that `lhs = rhs` has the exact complete root set `claimed_roots` via the
/// explicit nonzero split factorization `leading * prod_i (x - root_i)^multiplicity_i`.
pub fn check_poly_root_set_q(
    lhs: &CertExpr,
    rhs: &CertExpr,
    var: &str,
    claimed_roots: &[CertRat],
    leading: &CertRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<(), CertError> {
    let lead_exact = leading.to_exact(budget.max_int_bits)?;
    if lead_exact.is_zero() {
        return Err(CertError::NonCanonicalWitness);
    }
    let mut claimed_set = BTreeSet::new();
    for root in claimed_roots {
        root.to_exact(budget.max_int_bits)?;
        if !claimed_set.insert(root.clone()) {
            return Err(CertError::NonCanonicalWitness);
        }
    }
    let mut witness_set = BTreeSet::new();
    let mut factored = vec![lead_exact];
    for factor in factors {
        if factor.multiplicity == 0 {
            return Err(CertError::NonCanonicalWitness);
        }
        if factor.multiplicity > budget.max_exponent {
            return Err(CertError::BudgetExceeded("exponent"));
        }
        let r_exact = factor.root.to_exact(budget.max_int_bits)?;
        if !witness_set.insert(factor.root.clone()) {
            return Err(CertError::NonCanonicalWitness);
        }
        let linear = vec![r_exact.neg(), ExactRat::one()];
        let powered = poly_pow(&linear, factor.multiplicity, budget)?;
        factored = poly_mul(&factored, &powered, budget)?;
    }
    if claimed_set != witness_set {
        return Err(CertError::ConclusionMismatch);
    }
    let left_vec = normalize_poly_q(lhs, var, budget)?;
    let right_vec = normalize_poly_q(rhs, var, budget)?;
    let diff = poly_sub(&left_vec, &right_vec, budget.max_int_bits)?;
    if diff != factored {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks rational cancellation `num / den == rhs` over `Q`/`R`/`C` on `den != 0`
/// by replaying `den == denom_coeffs != 0`, `rhs == quotient_coeffs`, and
/// `num == denom_coeffs * quotient_coeffs`.
pub fn check_rational_cancel_q(
    num: &CertExpr,
    den: &CertExpr,
    rhs: &CertExpr,
    var: &str,
    denom_coeffs: &[CertRat],
    quotient_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let d_witness = decode_canonical_witness(denom_coeffs, budget)?;
    if d_witness.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let q_witness = decode_canonical_witness(quotient_coeffs, budget)?;
    let d_norm = normalize_poly_q(den, var, budget)?;
    let q_norm = normalize_poly_q(rhs, var, budget)?;
    if d_norm != d_witness || q_norm != q_witness {
        return Err(CertError::ConclusionMismatch);
    }
    let n_norm = normalize_poly_q(num, var, budget)?;
    let product = poly_mul(&d_witness, &q_witness, budget)?;
    if n_norm != product {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks univariate Euclidean polynomial division `dividend = divisor * quotient + remainder`
/// over `Q` with `divisor != 0` and strict Euclidean degree bound `remainder = 0 || deg(R) < deg(B)`.
#[allow(clippy::too_many_arguments)]
pub fn check_poly_div_q(
    dividend: &CertExpr,
    divisor: &CertExpr,
    quotient: &CertExpr,
    remainder: &CertExpr,
    var: &str,
    divisor_coeffs: &[CertRat],
    quotient_coeffs: &[CertRat],
    remainder_coeffs: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    let b_witness = decode_canonical_witness(divisor_coeffs, budget)?;
    if b_witness.is_empty() {
        return Err(CertError::NonCanonicalWitness);
    }
    let q_witness = decode_canonical_witness(quotient_coeffs, budget)?;
    let r_witness = decode_canonical_witness(remainder_coeffs, budget)?;
    if r_witness.len() >= b_witness.len() {
        return Err(CertError::ConclusionMismatch);
    }
    let b_norm = normalize_poly_q(divisor, var, budget)?;
    let q_norm = normalize_poly_q(quotient, var, budget)?;
    let r_norm = normalize_poly_q(remainder, var, budget)?;
    if b_norm != b_witness || q_norm != q_witness || r_norm != r_witness {
        return Err(CertError::ConclusionMismatch);
    }
    let a_norm = normalize_poly_q(dividend, var, budget)?;
    let bq = poly_mul(&b_witness, &q_witness, budget)?;
    let rhs = poly_add(&bq, &r_witness, budget.max_int_bits)?;
    if a_norm != rhs {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

pub(crate) fn decode_canonical_witness(
    coeffs: &[CertRat],
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    if coeffs.len() > budget.max_degree.saturating_add(1) {
        return Err(CertError::BudgetExceeded("polynomial_degree"));
    }
    parse_canonical_poly(coeffs, budget.max_int_bits)
}

fn eval_poly(
    expr: &CertExpr,
    var: &str,
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<Vec<ExactRat>, CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("expr_depth"));
    }
    *nodes += 1;
    if *nodes > budget.max_nodes {
        return Err(CertError::BudgetExceeded("expr_nodes"));
    }
    match expr {
        CertExpr::Rat { value } => {
            let exact = value.to_exact(budget.max_int_bits)?;
            Ok(if exact.is_zero() {
                Vec::new()
            } else {
                vec![exact]
            })
        }
        CertExpr::Var { name } => {
            if name != var {
                return Err(CertError::UnboundVariable(name.clone()));
            }
            Ok(vec![ExactRat::zero(), ExactRat::one()])
        }
        CertExpr::Add { left, right } => {
            let a = eval_poly(left, var, budget, depth + 1, nodes)?;
            let b = eval_poly(right, var, budget, depth + 1, nodes)?;
            poly_add(&a, &b, budget.max_int_bits)
        }
        CertExpr::Sub { left, right } => {
            let a = eval_poly(left, var, budget, depth + 1, nodes)?;
            let b = eval_poly(right, var, budget, depth + 1, nodes)?;
            poly_sub(&a, &b, budget.max_int_bits)
        }
        CertExpr::Mul { left, right } => {
            let a = eval_poly(left, var, budget, depth + 1, nodes)?;
            let b = eval_poly(right, var, budget, depth + 1, nodes)?;
            poly_mul(&a, &b, budget)
        }
        CertExpr::Pow { base, exp } => {
            if *exp > budget.max_exponent {
                return Err(CertError::BudgetExceeded("exponent"));
            }
            let b = eval_poly(base, var, budget, depth + 1, nodes)?;
            poly_pow(&b, *exp, budget)
        }
        _ => Err(CertError::UnsupportedOperator),
    }
}

pub(crate) fn poly_add(
    a: &[ExactRat],
    b: &[ExactRat],
    max_bits: u64,
) -> Result<Vec<ExactRat>, CertError> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let x = a.get(i).cloned().unwrap_or_else(ExactRat::zero);
        let y = b.get(i).cloned().unwrap_or_else(ExactRat::zero);
        out.push(x.checked_add(&y, max_bits)?);
    }
    Ok(trim_zeros(out))
}

pub(crate) fn poly_sub(
    a: &[ExactRat],
    b: &[ExactRat],
    max_bits: u64,
) -> Result<Vec<ExactRat>, CertError> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let x = a.get(i).cloned().unwrap_or_else(ExactRat::zero);
        let y = b.get(i).cloned().unwrap_or_else(ExactRat::zero);
        out.push(x.checked_sub(&y, max_bits)?);
    }
    Ok(trim_zeros(out))
}

pub(crate) fn poly_mul(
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

pub(crate) fn poly_pow(
    base: &[ExactRat],
    mut exp: u32,
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    let mut acc = vec![ExactRat::one()];
    let mut cur = base.to_vec();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = poly_mul(&acc, &cur, budget)?;
        }
        exp >>= 1;
        if exp > 0 {
            cur = poly_mul(&cur, &cur, budget)?;
        }
    }
    Ok(trim_zeros(acc))
}

pub(crate) fn trim_zeros(mut coeffs: Vec<ExactRat>) -> Vec<ExactRat> {
    while coeffs.last().is_some_and(ExactRat::is_zero) {
        coeffs.pop();
    }
    coeffs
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
    Ok(trim_zeros(out))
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
    Ok(trim_zeros(out))
}

pub(crate) fn poly_eval(p: &[ExactRat], x: &ExactRat, bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for coeff in p.iter().rev() {
        acc = acc.checked_mul(x, bits)?.checked_add(coeff, bits)?;
    }
    Ok(acc)
}
