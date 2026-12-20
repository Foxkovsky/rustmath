//! Extended route dispatchers keeping `check.rs` compact and modular.

use crate::eigen_q::check_matrix_eigen_q;
use crate::schema::{BaseSet, CertExpr, Claim, Conclusion, Witness};
use crate::series_q::check_geo_series_q;
use crate::{Budget, CertError, Verdict};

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
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    if !claim.targets.is_empty() {
        return Err(CertError::InvalidTargetArity);
    }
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
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    if !claim.targets.is_empty() {
        return Err(CertError::InvalidTargetArity);
    }
    let CertExpr::GeoSeries { first_term, ratio } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if first_term != w_first || ratio != w_ratio {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_geo_series_q(first_term, ratio, sum, budget)?;
    Ok(Verdict::Accepted)
}
