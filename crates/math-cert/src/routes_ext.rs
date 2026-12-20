//! Extended route dispatchers keeping `check.rs` compact and modular.

use crate::calc_ext_q::{
    check_laplace_poly_q, check_taylor_poly_q, check_vec_cross3_q, check_vec_dot_q,
};
use crate::complex_q::check_complex_arith_q;
use crate::conic_q::check_conic_q;
use crate::decomp_q::{check_lu_decomp_q, check_nullspace_vec_q};
use crate::discrete_q::{
    check_bezout_gcd_q, check_combinatorics_q, check_lcm_via_bezout_q, check_mod_inverse_q,
};
use crate::eigen_q::check_matrix_eigen_q;
use crate::ode_poly_q::check_ode_poly_q;
use crate::schema::{BaseSet, CertExpr, Claim, Conclusion, Witness};
use crate::series_q::check_geo_series_q;
use crate::{Budget, CertError, Verdict};

fn require_closed_constant_claim(claim: &Claim) -> Result<(), CertError> {
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    if !claim.targets.is_empty() {
        return Err(CertError::InvalidTargetArity);
    }
    Ok(())
}

pub(crate) fn dispatch_ext_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Option<Result<Verdict, CertError>> {
    match (&claim.conclusion, witness) {
        (Conclusion::MatrixEigenpair { .. }, Witness::MatrixEigenQ { .. }) => {
            Some(verify_matrix_eigen_route(claim, witness, budget))
        }
        (Conclusion::GeoSeriesSum { .. }, Witness::GeoSeriesQ { .. }) => {
            Some(verify_geo_series_route(claim, witness, budget))
        }
        (Conclusion::ComplexValue { .. }, Witness::ComplexArithQ { .. }) => {
            Some(verify_complex_arith_route(claim, witness, budget))
        }
        (Conclusion::CombValue { .. }, Witness::CombinatoricsQ { .. }) => {
            Some(verify_combinatorics_route(claim, witness, budget))
        }
        (
            Conclusion::GcdValue { .. }
            | Conclusion::LcmValue { .. }
            | Conclusion::ModInverseValue { .. },
            Witness::NumberTheoryQ { .. },
        ) => Some(verify_number_theory_route(claim, witness)),
        (Conclusion::ConicClass { .. }, Witness::ConicCheckQ { .. }) => {
            Some(verify_conic_route(claim, witness, budget))
        }
        (
            Conclusion::MatrixLuDecomp { .. } | Conclusion::MatrixNullspaceVec { .. },
            Witness::MatrixDecompQ { .. },
        ) => Some(verify_matrix_decomp_route(claim, witness, budget)),
        (Conclusion::OdePolySolution { .. }, Witness::OdePolyQ { .. }) => {
            Some(verify_ode_poly_route(claim, witness, budget))
        }
        (Conclusion::TaylorCoeffs { .. }, Witness::TaylorPolyQ { .. }) => {
            Some(verify_taylor_poly_route(claim, witness, budget))
        }
        (
            Conclusion::VectorDotValue { .. } | Conclusion::VectorCross3Value { .. },
            Witness::VectorAlgebraQ { .. },
        ) => Some(verify_vector_algebra_route(claim, witness, budget)),
        (Conclusion::LaplacePolyCoeffs { .. }, Witness::LaplacePolyQ { .. }) => {
            Some(verify_laplace_poly_route(claim, witness, budget))
        }
        _ => crate::routes_ext2::dispatch_ext2_route(claim, witness, budget),
    }
}

pub(crate) fn verify_matrix_eigen_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::MatrixEigenpair {
            eigenvalue,
            eigenvector,
        },
        Witness::MatrixEigenQ { matrix },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::Matrix { rows } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if rows != matrix {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_matrix_eigen_q(matrix, eigenvalue, eigenvector, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_geo_series_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::GeoSeriesSum { sum },
        Witness::GeoSeriesQ {
            first_term: w_first,
            ratio: w_ratio,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::GeoSeries { first_term, ratio } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if first_term != w_first || ratio != w_ratio {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_geo_series_q(first_term, ratio, sum, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_complex_arith_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::ComplexValue { value }, Witness::ComplexArithQ { value: w_val }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if claim.base_set != BaseSet::Complex {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::ComplexArith { expr } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if value != w_val {
        return Err(CertError::ConclusionMismatch);
    }
    check_complex_arith_q(expr, value, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_combinatorics_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::CombValue { decimal }, Witness::CombinatoricsQ { decimal: w_dec }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Integers | BaseSet::Rationals | BaseSet::Reals
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::Combinatorics { comb_op, n, k } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if decimal != w_dec {
        return Err(CertError::ConclusionMismatch);
    }
    check_combinatorics_q(*comb_op, *n, *k, decimal, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_number_theory_route(
    claim: &Claim,
    witness: &Witness,
) -> Result<Verdict, CertError> {
    let Witness::NumberTheoryQ {
        gcd,
        bezout_u,
        bezout_v,
    } = witness
    else {
        return Err(CertError::RouteMismatch);
    };
    if claim.base_set != BaseSet::Integers {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    match (&claim.problem, &claim.conclusion) {
        (CertExpr::GcdPair { a, b }, Conclusion::GcdValue { gcd: claimed }) => {
            if gcd != claimed {
                return Err(CertError::ConclusionMismatch);
            }
            check_bezout_gcd_q(*a, *b, *claimed, *bezout_u, *bezout_v)?;
        }
        (CertExpr::LcmPair { a, b }, Conclusion::LcmValue { lcm }) => {
            check_lcm_via_bezout_q(*a, *b, *gcd, *lcm, *bezout_u, *bezout_v)?;
        }
        (CertExpr::ModInverse { a, modulus }, Conclusion::ModInverseValue { inverse }) => {
            check_mod_inverse_q(*a, *modulus, *inverse)?;
        }
        _ => return Err(CertError::ProblemConclusionMismatch),
    }
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_conic_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::ConicClass { family, center }, Witness::ConicCheckQ { coeffs: w_coeffs }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::Conic { coeffs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if coeffs != w_coeffs {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let center_ref = center.as_ref().map(|(h, k)| (h, k));
    check_conic_q(coeffs, *family, center_ref, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_matrix_decomp_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let Witness::MatrixDecompQ { matrix } = witness else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::Matrix { rows } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if rows != matrix {
        return Err(CertError::ProblemConclusionMismatch);
    }
    match &claim.conclusion {
        Conclusion::MatrixLuDecomp {
            p_mat,
            l_mat,
            u_mat,
        } => check_lu_decomp_q(p_mat, matrix, l_mat, u_mat, budget)?,
        Conclusion::MatrixNullspaceVec { vector } => check_nullspace_vec_q(matrix, vector, budget)?,
        _ => return Err(CertError::RouteMismatch),
    }
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_ode_poly_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::OdePolySolution { solution_coeffs },
        Witness::OdePolyQ {
            solution_coeffs: w_coeffs,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::OdeLinearConst {
        a2,
        a1,
        a0,
        forcing,
        ic,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if solution_coeffs != w_coeffs {
        return Err(CertError::ConclusionMismatch);
    }
    let ic_ref = ic.as_ref().map(|(x0, y0)| (x0, y0));
    check_ode_poly_q(a2, a1, a0, forcing, solution_coeffs, ic_ref, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_taylor_poly_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::TaylorCoeffs { coeffs }, Witness::TaylorPolyQ { coeffs: w_coeffs }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::TaylorPoly { poly, x0 } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if coeffs != w_coeffs {
        return Err(CertError::ConclusionMismatch);
    }
    check_taylor_poly_q(poly, x0, coeffs, budget)?;
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_vector_algebra_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let Witness::VectorAlgebraQ { u: w_u, v: w_v } = witness else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::VectorPair { u, v } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if u != w_u || v != w_v {
        return Err(CertError::ProblemConclusionMismatch);
    }
    match &claim.conclusion {
        Conclusion::VectorDotValue { value } => check_vec_dot_q(u, v, value, budget)?,
        Conclusion::VectorCross3Value { vector } => check_vec_cross3_q(u, v, vector, budget)?,
        _ => return Err(CertError::RouteMismatch),
    }
    Ok(Verdict::Accepted)
}

pub(crate) fn verify_laplace_poly_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::LaplacePolyCoeffs { laplace_coeffs },
        Witness::LaplacePolyQ { time_poly: w_poly },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::LaplacePoly { time_poly } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if time_poly != w_poly {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_laplace_poly_q(time_poly, laplace_coeffs, budget)?;
    Ok(Verdict::Accepted)
}
