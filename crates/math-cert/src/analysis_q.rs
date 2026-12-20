//! Independent Micro-TCB checkers for polynomial nonlinear systems (`NonlinearSystemQ`),
//! signed-partition polynomial area (`PolyAreaSplitQ`), and polynomial function analysis
//! extrema/inflection classification (`FuncExtremaQ`).
//!
//! Mirrors `formal/lean/NonlinearSystemCert.lean`, `formal/lean/AreaSplitCert.lean`,
//! and `formal/lean/FuncAnalysisCert.lean`.

use crate::multivar_q::{mv_eval, parse_mv_poly};
use crate::ode_poly_q::{parse_canonical_poly, poly_deriv, poly_eval};
use crate::rat::{CertRat, ExactRat};
use crate::schema_types::{FuncFeatureKind, MvTerm};
use crate::{Budget, CertError};

/// Verifies that `tuples` are pairwise distinct rational points in `Q^arity` satisfying
/// every polynomial equation `F_j(pt) = 0`.
pub fn check_nonlinear_system_q(
    arity: usize,
    equations: &[Vec<MvTerm>],
    tuples: &[Vec<CertRat>],
    budget: &Budget,
) -> Result<(), CertError> {
    if arity == 0 || equations.is_empty() {
        return Err(CertError::ProblemConclusionMismatch);
    }
    if equations.len() > budget.max_nodes || tuples.len() > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let bits = budget.max_int_bits;
    let mut parsed_eqs = Vec::with_capacity(equations.len());
    for eq in equations {
        parsed_eqs.push(parse_mv_poly(arity, eq, budget)?);
    }
    let mut parsed_pts: Vec<Vec<ExactRat>> = Vec::with_capacity(tuples.len());
    for pt_raw in tuples {
        if pt_raw.len() != arity {
            return Err(CertError::ProblemConclusionMismatch);
        }
        let mut pt = Vec::with_capacity(arity);
        for coord in pt_raw {
            pt.push(coord.to_exact(bits)?);
        }
        if parsed_pts.contains(&pt) {
            return Err(CertError::NonCanonicalWitness);
        }
        for eq in &parsed_eqs {
            if !mv_eval(eq, &pt, bits)?.is_zero() {
                return Err(CertError::ConclusionMismatch);
            }
        }
        parsed_pts.push(pt);
    }
    Ok(())
}

/// Verifies `integral_{lower}^{upper} |p(x)| dx = area` via antiderivative `F' = p` and
/// signed subintervals `[z_0 < z_1 < ... < z_r]` with `z_0 = lower`, `z_r = upper`.
#[allow(clippy::too_many_arguments)]
pub fn check_poly_area_split_q(
    poly: &[CertRat],
    lower: &CertRat,
    upper: &CertRat,
    antideriv: &[CertRat],
    nodes: &[CertRat],
    signs: &[bool],
    area: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    if poly.len() > budget.max_degree + 1 || antideriv.len() > budget.max_degree + 2 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    if nodes.len() < 2 || signs.len() + 1 != nodes.len() {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let bits = budget.max_int_bits;
    let p = parse_canonical_poly(poly, bits)?;
    let f = parse_canonical_poly(antideriv, bits)?;
    if poly_deriv(&f, bits)? != p {
        return Err(CertError::ConclusionMismatch);
    }
    let lo = lower.to_exact(bits)?;
    let hi = upper.to_exact(bits)?;
    let claimed = area.to_exact(bits)?;
    let mut pts = Vec::with_capacity(nodes.len());
    for n in nodes {
        pts.push(n.to_exact(bits)?);
    }
    if pts.first() != Some(&lo) || pts.last() != Some(&hi) {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let half = CertRat::new(1, 2).to_exact(bits)?;
    let mut total = ExactRat::zero();
    for (pair, &pos) in pts.windows(2).zip(signs.iter()) {
        let (a, b) = (&pair[0], &pair[1]);
        if a.cmp_exact(b) != core::cmp::Ordering::Less {
            return Err(CertError::NonCanonicalWitness);
        }
        let mid = a.checked_add(b, bits)?.checked_mul(&half, bits)?;
        let p_mid = poly_eval(&p, &mid, bits)?;
        let signed_mid = if pos { p_mid } else { p_mid.neg() };
        if signed_mid.sign_i8() < 0 {
            return Err(CertError::ConclusionMismatch);
        }
        let diff = poly_eval(&f, b, bits)?.checked_sub(&poly_eval(&f, a, bits)?, bits)?;
        let sub_area = if pos { diff } else { diff.neg() };
        if sub_area.sign_i8() < 0 {
            return Err(CertError::ConclusionMismatch);
        }
        total = total.checked_add(&sub_area, bits)?;
    }
    if total != claimed {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies that `(x0, y0)` is a certified local min, local max, or inflection point of `p(x)`.
pub fn check_func_feature_q(
    poly: &[CertRat],
    x0: &CertRat,
    y0: &CertRat,
    kind: FuncFeatureKind,
    budget: &Budget,
) -> Result<(), CertError> {
    if poly.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let bits = budget.max_int_bits;
    let p = parse_canonical_poly(poly, bits)?;
    let x = x0.to_exact(bits)?;
    let y = y0.to_exact(bits)?;
    if poly_eval(&p, &x, bits)? != y {
        return Err(CertError::ConclusionMismatch);
    }
    let d1 = poly_deriv(&p, bits)?;
    let d2 = poly_deriv(&d1, bits)?;
    let d3 = poly_deriv(&d2, bits)?;
    let v1 = poly_eval(&d1, &x, bits)?;
    let v2 = poly_eval(&d2, &x, bits)?;
    let v3 = poly_eval(&d3, &x, bits)?;
    let ok = match kind {
        FuncFeatureKind::LocalMin => v1.is_zero() && v2.sign_i8() > 0,
        FuncFeatureKind::LocalMax => v1.is_zero() && v2.sign_i8() < 0,
        FuncFeatureKind::Inflection => v2.is_zero() && !v3.is_zero(),
    };
    if !ok {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
