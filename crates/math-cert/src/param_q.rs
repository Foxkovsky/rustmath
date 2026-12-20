//! Independent Micro-TCB checker for parametric linear equations `A(p) * x + B(p) = 0`.
//!
//! Verifies:
//! 1. `lhs - rhs` is strictly affine in `x`: `A(p) * x + B(p)` with polynomial coefficients in `p`.
//! 2. `A(p) = a_leading * prod_i (p - r_i)^m_i` with nonzero `a_leading` and strictly increasing `r_i`.
//! 3. Generic root `N(p) / D(p)` satisfies `D(p) * d_cofactor(p) = A(p)` (proving `A(p) != 0 => D(p) != 0`)
//!    and `A(p) * N(p) + B(p) * D(p) = 0` identically in `p`.
//! 4. Exceptional branches cover every `r_i` in strictly increasing order with exact outcome
//!    `AllBaseSet` iff `B(r_i) = 0` and `NoSolution` iff `B(r_i) != 0`.

use crate::ineq_q::expand_sorted_factors;
use crate::poly_q::{
    decode_canonical_witness, normalize_poly_q, poly_add, poly_mul, poly_pow, poly_sub, trim_zeros,
};
use crate::rat::{CertRat, ExactRat};
use crate::schema::{CertExpr, ParamDegenerateOutcome, ParamExceptionalBranch, RootFactor};
use crate::{Budget, CertError};

/// Verifies a complete covering-partition parametric linear solution over `Q`/`R`/`C`.
#[allow(clippy::too_many_arguments)]
pub fn check_parametric_linear_q(
    lhs: &CertExpr,
    rhs: &CertExpr,
    var_x: &str,
    param: &str,
    generic_root: &CertExpr,
    exceptional: &[ParamExceptionalBranch],
    a_leading: &CertRat,
    a_factors: &[RootFactor],
    d_cofactor: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    if var_x == param {
        return Err(CertError::InvalidTargetArity);
    }
    let lead_exact = a_leading.to_exact(budget.max_int_bits)?;
    if lead_exact.is_zero() {
        return Err(CertError::NonCanonicalWitness);
    }
    let (a_factored, sorted_roots) = expand_sorted_factors(&lead_exact, a_factors, budget)?;
    let cofactor_poly = decode_canonical_witness(d_cofactor, budget)?;

    let mut nodes = 0usize;
    let (la, lb) = eval_affine(lhs, var_x, param, budget, 0, &mut nodes)?;
    let (ra, rb) = eval_affine(rhs, var_x, param, budget, 0, &mut nodes)?;
    let a_poly = poly_sub(&la, &ra, budget.max_int_bits)?;
    let b_poly = poly_sub(&lb, &rb, budget.max_int_bits)?;
    if a_poly != a_factored {
        return Err(CertError::ConclusionMismatch);
    }

    let (n_poly, d_poly) = extract_generic_fraction(generic_root, param, budget)?;
    if poly_mul(&d_poly, &cofactor_poly, budget)? != a_poly {
        return Err(CertError::ConclusionMismatch);
    }
    let an = poly_mul(&a_poly, &n_poly, budget)?;
    let bd = poly_mul(&b_poly, &d_poly, budget)?;
    if !poly_add(&an, &bd, budget.max_int_bits)?.is_empty() {
        return Err(CertError::ConclusionMismatch);
    }

    verify_exceptional_branches(&b_poly, &sorted_roots, exceptional, budget.max_int_bits)
}

fn extract_generic_fraction(
    expr: &CertExpr,
    param: &str,
    budget: &Budget,
) -> Result<(Vec<ExactRat>, Vec<ExactRat>), CertError> {
    match expr {
        CertExpr::Div { num, den } => {
            let n = normalize_poly_q(num, param, budget)?;
            let d = normalize_poly_q(den, param, budget)?;
            if d.is_empty() {
                return Err(CertError::NonCanonicalWitness);
            }
            Ok((n, d))
        }
        other => {
            let n = normalize_poly_q(other, param, budget)?;
            Ok((n, vec![ExactRat::one()]))
        }
    }
}

fn verify_exceptional_branches(
    b_poly: &[ExactRat],
    sorted_roots: &[(CertRat, u32)],
    claimed: &[ParamExceptionalBranch],
    max_bits: u64,
) -> Result<(), CertError> {
    if claimed.len() != sorted_roots.len() {
        return Err(CertError::IncompleteCasePartition);
    }
    for (branch, (root_rat, _)) in claimed.iter().zip(sorted_roots.iter()) {
        let claimed_val = branch.param_value.to_exact(max_bits)?;
        if &branch.param_value != root_rat {
            return Err(CertError::IncompleteCasePartition);
        }
        let b_val = poly_eval(b_poly, &claimed_val, max_bits)?;
        let expected_outcome = if b_val.is_zero() {
            ParamDegenerateOutcome::AllBaseSet
        } else {
            ParamDegenerateOutcome::NoSolution
        };
        if branch.outcome != expected_outcome {
            return Err(CertError::ConclusionMismatch);
        }
    }
    Ok(())
}

fn poly_eval(coeffs: &[ExactRat], x: &ExactRat, max_bits: u64) -> Result<ExactRat, CertError> {
    let mut acc = ExactRat::zero();
    for c in coeffs.iter().rev() {
        let prod = acc.checked_mul(x, max_bits)?;
        acc = prod.checked_add(c, max_bits)?;
    }
    Ok(acc)
}

type AffinePoly = (Vec<ExactRat>, Vec<ExactRat>);

fn eval_affine(
    expr: &CertExpr,
    var_x: &str,
    param: &str,
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<AffinePoly, CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("ast_depth"));
    }
    *nodes += 1;
    if *nodes > budget.max_nodes {
        return Err(CertError::BudgetExceeded("ast_nodes"));
    }
    match expr {
        CertExpr::Rat { value } => {
            let r = value.to_exact(budget.max_int_bits)?;
            Ok((Vec::new(), trim_zeros(vec![r])))
        }
        CertExpr::Var { name } if name == var_x => Ok((vec![ExactRat::one()], Vec::new())),
        CertExpr::Var { name } if name == param => {
            Ok((Vec::new(), vec![ExactRat::zero(), ExactRat::one()]))
        }
        CertExpr::Var { name } => Err(CertError::UnboundVariable(name.clone())),
        CertExpr::Add { left, right } => {
            let (a1, b1) = eval_affine(left, var_x, param, budget, depth + 1, nodes)?;
            let (a2, b2) = eval_affine(right, var_x, param, budget, depth + 1, nodes)?;
            Ok((
                poly_add(&a1, &a2, budget.max_int_bits)?,
                poly_add(&b1, &b2, budget.max_int_bits)?,
            ))
        }
        CertExpr::Sub { left, right } => {
            let (a1, b1) = eval_affine(left, var_x, param, budget, depth + 1, nodes)?;
            let (a2, b2) = eval_affine(right, var_x, param, budget, depth + 1, nodes)?;
            Ok((
                poly_sub(&a1, &a2, budget.max_int_bits)?,
                poly_sub(&b1, &b2, budget.max_int_bits)?,
            ))
        }
        CertExpr::Mul { left, right } => {
            let lhs = eval_affine(left, var_x, param, budget, depth + 1, nodes)?;
            let rhs = eval_affine(right, var_x, param, budget, depth + 1, nodes)?;
            mul_affine(&lhs, &rhs, budget)
        }
        CertExpr::Pow { base, exp } => {
            if *exp > budget.max_exponent {
                return Err(CertError::BudgetExceeded("exponent"));
            }
            match *exp {
                0 => {
                    eval_affine(base, var_x, param, budget, depth + 1, nodes)?;
                    Ok((Vec::new(), vec![ExactRat::one()]))
                }
                1 => eval_affine(base, var_x, param, budget, depth + 1, nodes),
                k => {
                    let (a, b) = eval_affine(base, var_x, param, budget, depth + 1, nodes)?;
                    if !a.is_empty() {
                        return Err(CertError::UnsupportedOperator);
                    }
                    Ok((Vec::new(), poly_pow(&b, k, budget)?))
                }
            }
        }
        _ => Err(CertError::UnsupportedOperator),
    }
}

fn mul_affine(
    lhs: &AffinePoly,
    rhs: &AffinePoly,
    budget: &Budget,
) -> Result<AffinePoly, CertError> {
    let ((a1, b1), (a2, b2)) = (lhs, rhs);
    if a1.is_empty() {
        Ok((poly_mul(b1, a2, budget)?, poly_mul(b1, b2, budget)?))
    } else if a2.is_empty() {
        Ok((poly_mul(a1, b2, budget)?, poly_mul(b1, b2, budget)?))
    } else {
        Err(CertError::UnsupportedOperator)
    }
}
