//! Top-level certificate replay and fail-closed contract validation.

use std::collections::BTreeSet;

use crate::ineq_q::check_poly_ineq_q;
use crate::linear_q::check_linear_system_q;
use crate::param_q::check_parametric_linear_q;
use crate::poly_q::{check_poly_identity_q, check_poly_root_set_q, check_rational_cancel_q};
use crate::schema::{
    BaseSet, CertExpr, CertInterval, CertificateEnvelope, Claim, Completeness, Conclusion,
    ParamExceptionalBranch, RootFactor, Witness, reject_duplicate_json_keys,
};
use crate::{Budget, CertError, Verdict};

/// Supported envelope format version.
pub const CERT_VERSION: u32 = 1;

/// Parses and verifies a JSON certificate against an independently supplied `expected_claim`.
pub fn verify_certificate_json(
    json: &str,
    expected_claim: &Claim,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    reject_duplicate_json_keys(json)?;
    let envelope: CertificateEnvelope = serde_json::from_str(json)
        .map_err(|_| CertError::MalformedEnvelope("invalid_certificate_schema"))?;
    verify_certificate(&envelope, expected_claim, budget)
}

/// Verifies a parsed [`CertificateEnvelope`] against an independently supplied `expected_claim`.
pub fn verify_certificate(
    envelope: &CertificateEnvelope,
    expected_claim: &Claim,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if envelope.version != CERT_VERSION {
        return Err(CertError::UnsupportedVersion(envelope.version));
    }
    if &envelope.claim != expected_claim {
        return Err(CertError::ClaimMismatch);
    }
    check_bound_variables(&envelope.claim)?;
    check_domain_exclusions(&envelope.claim)?;
    dispatch_route(&envelope.claim, &envelope.witness, budget)
}

fn dispatch_route(claim: &Claim, witness: &Witness, budget: &Budget) -> Result<Verdict, CertError> {
    match (&claim.conclusion, witness) {
        (Conclusion::Identity { lhs, rhs }, Witness::PolyIdentityQ { coeffs }) => {
            verify_poly_identity_route(claim, lhs, rhs, coeffs, budget)
        }
        (
            Conclusion::Identity { lhs, rhs },
            Witness::RationalCancelQ {
                denom_coeffs,
                quotient_coeffs,
            },
        ) => verify_rational_cancel_route(claim, lhs, rhs, denom_coeffs, quotient_coeffs, budget),
        (Conclusion::RootSet { roots }, Witness::PolyRootSetQ { leading, factors }) => {
            verify_poly_root_set_route(claim, roots, leading, factors, budget)
        }
        (Conclusion::LinearSolution { values }, Witness::LinearSystemQ { inverse }) => {
            verify_linear_system_route(claim, values, inverse, budget)
        }
        (
            Conclusion::IntervalSet { intervals },
            Witness::PolySignIntervalQ { leading, factors },
        ) => verify_poly_ineq_route(claim, intervals, leading, factors, budget),
        (
            Conclusion::ParametricLinear {
                param,
                generic_root,
                exceptional,
            },
            Witness::ParametricLinearQ {
                a_leading,
                a_factors,
                d_cofactor,
            },
        ) => verify_parametric_linear_route(
            claim,
            param,
            generic_root,
            exceptional,
            a_leading,
            a_factors,
            d_cofactor,
            budget,
        ),
        (Conclusion::RootSet { .. }, Witness::SubstitutionOnly { .. }) => {
            if claim.completeness == Completeness::Complete {
                return Err(CertError::CompletenessUnproved);
            }
            Err(CertError::UnsupportedRoute)
        }
        (Conclusion::CaseSplit { branches }, Witness::CasePartition { covered_params }) => {
            check_case_partition(branches, covered_params)
        }
        _ => Err(CertError::RouteMismatch),
    }
}

fn verify_poly_identity_route(
    claim: &Claim,
    lhs: &CertExpr,
    rhs: &CertExpr,
    coeffs: &[crate::rat::CertRat],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if claim.base_set != BaseSet::Rationals {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq {
        lhs: prob_lhs,
        rhs: prob_rhs,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if prob_lhs.as_ref() != lhs || prob_rhs.as_ref() != rhs {
        return Err(CertError::ProblemConclusionMismatch);
    }
    check_poly_identity_q(lhs, rhs, var, coeffs, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_rational_cancel_route(
    claim: &Claim,
    lhs: &CertExpr,
    rhs: &CertExpr,
    denom_coeffs: &[crate::rat::CertRat],
    quotient_coeffs: &[crate::rat::CertRat],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq {
        lhs: prob_lhs,
        rhs: prob_rhs,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if prob_lhs.as_ref() != lhs || prob_rhs.as_ref() != rhs {
        return Err(CertError::ProblemConclusionMismatch);
    }
    let CertExpr::Div { num, den } = lhs else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_rational_cancel_q(num, den, rhs, var, denom_coeffs, quotient_coeffs, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_poly_root_set_route(
    claim: &Claim,
    roots: &[crate::rat::CertRat],
    leading: &crate::rat::CertRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_poly_root_set_q(lhs, rhs, var, roots, leading, factors, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_linear_system_route(
    claim: &Claim,
    values: &[crate::rat::CertRat],
    inverse: &[Vec<crate::rat::CertRat>],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let CertExpr::System { equations } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_linear_system_q(equations, &claim.targets, values, inverse, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_poly_ineq_route(
    claim: &Claim,
    intervals: &[CertInterval],
    leading: &crate::rat::CertRat,
    factors: &[RootFactor],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Ineq { rel, lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_poly_ineq_q(*rel, lhs, rhs, var, intervals, leading, factors, budget)?;
    Ok(Verdict::Accepted)
}

#[allow(clippy::too_many_arguments)]
fn verify_parametric_linear_route(
    claim: &Claim,
    param: &str,
    generic_root: &CertExpr,
    exceptional: &[ParamExceptionalBranch],
    a_leading: &crate::rat::CertRat,
    a_factors: &[RootFactor],
    d_cofactor: &[crate::rat::CertRat],
    budget: &Budget,
) -> Result<Verdict, CertError> {
    if !matches!(
        claim.base_set,
        BaseSet::Rationals | BaseSet::Reals | BaseSet::Complex
    ) {
        return Err(CertError::UnsupportedBaseSet);
    }
    if !claim.assumptions.is_empty() || !claim.domain_restrictions.is_empty() {
        return Err(CertError::UnexpectedSideConditions);
    }
    let [var] = claim.targets.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let CertExpr::Eq { lhs, rhs } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_parametric_linear_q(
        lhs,
        rhs,
        var,
        param,
        generic_root,
        exceptional,
        a_leading,
        a_factors,
        d_cofactor,
        budget,
    )?;
    Ok(Verdict::Accepted)
}

fn check_case_partition(
    branches: &[crate::schema::BranchSpec],
    covered_params: &[String],
) -> Result<Verdict, CertError> {
    if covered_params.is_empty() {
        return Err(CertError::IncompleteCasePartition);
    }
    for param in covered_params {
        let has_zero = branches.iter().any(|b| b.param == *param && b.equals_zero);
        let has_nonzero = branches.iter().any(|b| b.param == *param && !b.equals_zero);
        if !has_zero || !has_nonzero {
            return Err(CertError::IncompleteCasePartition);
        }
    }
    Err(CertError::UnsupportedRoute)
}

fn check_domain_exclusions(claim: &Claim) -> Result<(), CertError> {
    let mut denoms = Vec::new();
    collect_denominators(&claim.problem, &mut denoms);
    for denom in denoms {
        if expr_has_var(&denom) && !restriction_covers_nonzero(&claim.domain_restrictions, &denom) {
            return Err(CertError::LostDomainExclusion);
        }
    }
    Ok(())
}

fn restriction_covers_nonzero(restrictions: &[CertExpr], denom: &CertExpr) -> bool {
    let zero = CertExpr::Rat {
        value: crate::rat::CertRat::from_int(0),
    };
    restrictions.iter().any(|r| {
        matches!(
            r,
            CertExpr::Neq { lhs, rhs }
                if (lhs.as_ref() == denom && rhs.as_ref() == &zero)
                    || (rhs.as_ref() == denom && lhs.as_ref() == &zero)
        )
    })
}

fn collect_denominators(expr: &CertExpr, out: &mut Vec<CertExpr>) {
    match expr {
        CertExpr::Div { num, den } => {
            out.push(den.as_ref().clone());
            collect_denominators(num, out);
            collect_denominators(den, out);
        }
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right } => {
            collect_denominators(left, out);
            collect_denominators(right, out);
        }
        CertExpr::Pow { base, .. } => collect_denominators(base, out),
        CertExpr::Eq { lhs, rhs }
        | CertExpr::Neq { lhs, rhs }
        | CertExpr::Ineq { lhs, rhs, .. } => {
            collect_denominators(lhs, out);
            collect_denominators(rhs, out);
        }
        CertExpr::System { equations } => {
            for eq in equations {
                collect_denominators(eq, out);
            }
        }
        CertExpr::Rat { .. } | CertExpr::Var { .. } => {}
    }
}

fn expr_has_var(expr: &CertExpr) -> bool {
    match expr {
        CertExpr::Var { .. } => true,
        CertExpr::Rat { .. } => false,
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right } => expr_has_var(left) || expr_has_var(right),
        CertExpr::Pow { base, .. } => expr_has_var(base),
        CertExpr::Div { num, den } => expr_has_var(num) || expr_has_var(den),
        CertExpr::Eq { lhs, rhs }
        | CertExpr::Neq { lhs, rhs }
        | CertExpr::Ineq { lhs, rhs, .. } => expr_has_var(lhs) || expr_has_var(rhs),
        CertExpr::System { equations } => equations.iter().any(expr_has_var),
    }
}

fn check_bound_variables(claim: &Claim) -> Result<(), CertError> {
    let mut allowed: BTreeSet<&str> = claim.targets.iter().map(String::as_str).collect();
    if let Conclusion::CaseSplit { branches } = &claim.conclusion {
        for b in branches {
            allowed.insert(b.param.as_str());
        }
    }
    if let Conclusion::ParametricLinear { param, .. } = &claim.conclusion {
        allowed.insert(param.as_str());
    }
    let mut seen = BTreeSet::new();
    collect_vars(&claim.problem, &mut seen);
    if let Conclusion::Identity { lhs, rhs } = &claim.conclusion {
        collect_vars(lhs, &mut seen);
        collect_vars(rhs, &mut seen);
    }
    if let Conclusion::ParametricLinear { generic_root, .. } = &claim.conclusion {
        collect_vars(generic_root, &mut seen);
    }
    for var in seen {
        if !allowed.contains(var) {
            return Err(CertError::UnboundVariable(var.to_owned()));
        }
    }
    Ok(())
}

fn collect_vars<'a>(expr: &'a CertExpr, out: &mut BTreeSet<&'a str>) {
    match expr {
        CertExpr::Var { name } => {
            out.insert(name.as_str());
        }
        CertExpr::Rat { .. } => {}
        CertExpr::Add { left, right }
        | CertExpr::Sub { left, right }
        | CertExpr::Mul { left, right } => {
            collect_vars(left, out);
            collect_vars(right, out);
        }
        CertExpr::Pow { base, .. } => collect_vars(base, out),
        CertExpr::Div { num, den } => {
            collect_vars(num, out);
            collect_vars(den, out);
        }
        CertExpr::Eq { lhs, rhs }
        | CertExpr::Neq { lhs, rhs }
        | CertExpr::Ineq { lhs, rhs, .. } => {
            collect_vars(lhs, out);
            collect_vars(rhs, out);
        }
        CertExpr::System { equations } => {
            for eq in equations {
                collect_vars(eq, out);
            }
        }
    }
}
