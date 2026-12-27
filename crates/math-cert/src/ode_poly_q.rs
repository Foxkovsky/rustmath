//! Independent Micro-TCB checker for constant-coefficient linear ODE polynomial solutions over `Q[x]`.
//!
//! Mirrors `formal/lean/OdePolyCert.lean`:
//! Verifies `a2 * y''(x) + a1 * y'(x) + a0 * y(x) = forcing(x)` for all `x in Q`
//! and optional exact initial condition `y(x0) = y0`.

use crate::poly_q::{parse_canonical_poly, poly_add, poly_deriv, poly_eval, poly_scale};
use crate::rat::CertRat;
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
