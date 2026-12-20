//! Extended route dispatchers (Routes #21-#25) keeping `routes_ext.rs` compact.

use crate::multivar_q::{check_gradient_q, check_implicit_deriv_q, check_trig_circle_q};
use crate::ode_sum_q::{check_finite_sum_q, check_ode_system_q};
use crate::schema::{BaseSet, CertExpr, Claim, Conclusion, Witness};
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

pub(crate) fn dispatch_ext2_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Option<Result<Verdict, CertError>> {
    match (&claim.conclusion, witness) {
        (Conclusion::GradientPolys { .. }, Witness::GradPartialQ { .. }) => {
            Some(verify_grad_partial_route(claim, witness, budget))
        }
        (Conclusion::ImplicitSlope { .. }, Witness::ImplicitDerivQ { .. }) => {
            Some(verify_implicit_deriv_route(claim, witness, budget))
        }
        (Conclusion::TrigCirclePair { .. }, Witness::TrigCircleQ { .. }) => {
            Some(verify_trig_circle_route(claim, witness, budget))
        }
        (Conclusion::OdeSystemPolySolution { .. }, Witness::OdeSystemQ { .. }) => {
            Some(verify_ode_system_route(claim, witness, budget))
        }
        (Conclusion::FiniteSumValue { .. }, Witness::FiniteSumQ { .. }) => {
            Some(verify_finite_sum_route(claim, witness, budget))
        }
        _ => None,
    }
}

fn verify_grad_partial_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::GradientPolys { partials },
        Witness::GradPartialQ {
            partials: w_partials,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::MultivarPoly { arity, terms } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if partials != w_partials {
        return Err(CertError::ConclusionMismatch);
    }
    check_gradient_q(*arity, terms, partials, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_implicit_deriv_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::ImplicitSlope { slope }, Witness::ImplicitDerivQ { slope: w_slope }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::ImplicitCurve { terms, x0, y0 } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if slope != w_slope {
        return Err(CertError::ConclusionMismatch);
    }
    check_implicit_deriv_q(terms, x0, y0, slope, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_trig_circle_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::TrigCirclePair { cos_val, sin_val },
        Witness::TrigCircleQ {
            cos_val: w_cos,
            sin_val: w_sin,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::TrigCircle {
        op_kind,
        first,
        second,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if cos_val != w_cos || sin_val != w_sin {
        return Err(CertError::ConclusionMismatch);
    }
    let second_ref = second.as_ref().map(|(c, s)| (c, s));
    check_trig_circle_q(
        *op_kind,
        (&first.0, &first.1),
        second_ref,
        cos_val,
        sin_val,
        budget,
    )?;
    Ok(Verdict::Accepted)
}

fn verify_ode_system_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (
        Conclusion::OdeSystemPolySolution { solution_polys },
        Witness::OdeSystemQ {
            solution_polys: w_polys,
        },
    ) = (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::OdeSystemConst { matrix, forcing } = &claim.problem else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    if solution_polys != w_polys {
        return Err(CertError::ConclusionMismatch);
    }
    check_ode_system_q(matrix, forcing, solution_polys, budget)?;
    Ok(Verdict::Accepted)
}

fn verify_finite_sum_route(
    claim: &Claim,
    witness: &Witness,
    budget: &Budget,
) -> Result<Verdict, CertError> {
    let (Conclusion::FiniteSumValue { total }, Witness::FiniteSumQ { telescoping_poly }) =
        (&claim.conclusion, witness)
    else {
        return Err(CertError::RouteMismatch);
    };
    if !matches!(claim.base_set, BaseSet::Rationals | BaseSet::Reals) {
        return Err(CertError::UnsupportedBaseSet);
    }
    require_closed_constant_claim(claim)?;
    let CertExpr::FinitePolySum {
        term_poly,
        start,
        count,
    } = &claim.problem
    else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    check_finite_sum_q(term_poly, telescoping_poly, *start, *count, total, budget)?;
    Ok(Verdict::Accepted)
}
