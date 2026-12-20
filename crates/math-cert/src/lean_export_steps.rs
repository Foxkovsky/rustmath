//! Lean 4 proof-certificate encoders for compositional step routes (#31-#44).

use crate::lean_export::{fmt_mat, fmt_poly, fmt_rat};
use crate::lean_export_ext::fmt_row_op;
use crate::rat::CertRat;
use crate::schema::{
    CertExpr, CertRelOp, Conclusion, DerivStepKind, EqStepOpSpec, ImplicationOpSpec,
    IneqStepOpSpec, InjectiveMapSpec, PolyOutcomeKind, RatLimitTarget, Witness,
};

pub(crate) fn encode_step_route(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    encode_eq_ineq_step(problem, conclusion, witness)
        .or_else(|| encode_domain_outcome_inj_step(problem, conclusion, witness))
        .or_else(|| encode_sys_deriv_step(problem, conclusion, witness))
        .or_else(|| encode_integral_ftc_step(problem, conclusion, witness))
        .or_else(|| encode_ode_imp_trig_step(problem, conclusion, witness))
        .or_else(|| encode_limit_subst_step(problem, conclusion, witness))
}

fn encode_eq_ineq_step(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::PolyEqStep { lhs, rhs },
            Conclusion::EqStepResult {
                lhs_after,
                rhs_after,
            },
            Witness::EqStepQ { op_spec },
        ) => Some((
            "EqEquivCert",
            format!(
                "checkEqStep ({}) {} {} {} {}",
                fmt_eq_op(op_spec),
                fmt_poly(lhs),
                fmt_poly(rhs),
                fmt_poly(lhs_after),
                fmt_poly(rhs_after)
            ),
        )),
        (
            CertExpr::PolyIneqStep { rel, lhs, rhs },
            Conclusion::IneqStepResult {
                rel_after,
                lhs_after,
                rhs_after,
            },
            Witness::IneqStepQ { op_spec },
        ) => Some((
            "IneqStepCert",
            format!(
                "checkIneqStep ({}) {} {} {} {} {} {}",
                fmt_ineq_op(op_spec),
                fmt_ineq_dir(*rel),
                fmt_poly(lhs),
                fmt_poly(rhs),
                fmt_ineq_dir(*rel_after),
                fmt_poly(lhs_after),
                fmt_poly(rhs_after)
            ),
        )),
        _ => None,
    }
}

fn encode_domain_outcome_inj_step(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::DomainFilterProblem { guards, candidates },
            Conclusion::DomainFilterResult { kept, discarded },
            Witness::DomainFilterQ { .. },
        ) => Some((
            "DomainFilterCert",
            format!(
                "checkDomainFilter {} {} {} {}",
                fmt_mat(guards),
                fmt_poly(candidates),
                fmt_poly(kept),
                fmt_poly(discarded)
            ),
        )),
        (
            CertExpr::PolyEqStep { lhs, rhs },
            Conclusion::PolyOutcome { outcome },
            Witness::PolyOutcomeQ { .. },
        ) => {
            let k = match outcome {
                PolyOutcomeKind::Identity => ".identity",
                PolyOutcomeKind::NoSolution => ".noSolution",
            };
            Some((
                "PolyOutcomeCert",
                format!("checkPolyOutcome {} {} {k}", fmt_poly(lhs), fmt_poly(rhs)),
            ))
        }
        (
            CertExpr::InjectiveEval { lhs, rhs },
            Conclusion::InjectivePair { f_lhs, f_rhs },
            Witness::InjectiveStepQ { map_spec },
        ) => Some((
            "InjectiveCert",
            format!(
                "checkInjectiveStep ({}) ({}) ({}) ({}) ({})",
                fmt_inj_map(map_spec),
                fmt_rat(lhs),
                fmt_rat(rhs),
                fmt_rat(f_lhs),
                fmt_rat(f_rhs)
            ),
        )),
        _ => None,
    }
}

fn encode_sys_deriv_step(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::LinearSysRowOp {
                a_before,
                b_before,
                op_spec,
            },
            Conclusion::LinearSysTransformed { a_after, b_after },
            Witness::LinearSysStepQ { .. },
        ) => Some((
            "SystemEquivCert",
            format!(
                "checkLinearSysStep {} {} ({}) {} {} {} {}",
                a_before.len(),
                a_before.first().map_or(0, Vec::len),
                fmt_row_op(op_spec),
                fmt_mat(a_before),
                fmt_poly(b_before),
                fmt_mat(a_after),
                fmt_poly(b_after)
            ),
        )),
        (
            CertExpr::PolyPair { f, g },
            Conclusion::DerivStepResult { derivative },
            Witness::DerivStepQ { kind },
        ) => {
            let k = match kind {
                DerivStepKind::SumRule => ".sumRule",
                DerivStepKind::ProductRule => ".productRule",
                DerivStepKind::ChainRule => ".chainRule",
            };
            Some((
                "DerivStepCert",
                format!(
                    "checkDerivStep {k} {} {} {}",
                    fmt_poly(f),
                    fmt_poly(g),
                    fmt_poly(derivative)
                ),
            ))
        }
        _ => None,
    }
}

fn encode_integral_ftc_step(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::PolyPair { f: u, g: dv },
            Conclusion::IbpStepResult { remainder },
            Witness::IntegralIbpQ { v },
        ) => Some((
            "IntegralStepCert",
            format!(
                "checkIbpStep {} {} {} {}",
                fmt_poly(u),
                fmt_poly(dv),
                fmt_poly(v),
                fmt_poly(remainder)
            ),
        )),
        (
            CertExpr::PolyFunction { poly },
            Conclusion::USubstResult { antideriv },
            Witness::IntegralUSubstQ { outer_f, inner_g },
        ) => Some((
            "IntegralStepCert",
            format!(
                "checkUSubstStep {} {} {} {}",
                fmt_poly(outer_f),
                fmt_poly(inner_g),
                fmt_poly(poly),
                fmt_poly(antideriv)
            ),
        )),
        (
            CertExpr::PolyArea { poly, lower, upper },
            Conclusion::FtcBarResult { fa, fb, total },
            Witness::FtcBarQ { antideriv },
        ) => Some((
            "FtcBarCert",
            format!(
                "checkFtcBar {} {} ({}) ({}) ({}) ({}) ({})",
                fmt_poly(poly),
                fmt_poly(antideriv),
                fmt_rat(lower),
                fmt_rat(upper),
                fmt_rat(fa),
                fmt_rat(fb),
                fmt_rat(total)
            ),
        )),
        _ => None,
    }
}

fn encode_ode_imp_trig_step(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::PolyPair { f: p, g: q },
            Conclusion::OdeStepVerified,
            Witness::OdeStepQ { mu, y },
        ) => Some((
            "OdeStepCert",
            format!(
                "checkOdeIntegratingFactor {} {} {} {}",
                fmt_poly(p),
                fmt_poly(q),
                fmt_poly(mu),
                fmt_poly(y)
            ),
        )),
        (
            CertExpr::PolyEqStep { lhs, rhs },
            Conclusion::ImplicationResult {
                lhs_after,
                rhs_after,
            },
            Witness::ImplicationStepQ { op_spec },
        ) => Some((
            "ImplicationCert",
            format!(
                "checkImplicationStep ({}) {} {} {} {}",
                fmt_imp_op(op_spec),
                fmt_poly(lhs),
                fmt_poly(rhs),
                fmt_poly(lhs_after),
                fmt_poly(rhs_after)
            ),
        )),
        (
            CertExpr::TrigCosBound { target },
            Conclusion::TrigCosEqResult { point },
            Witness::TrigCosEqQ { .. },
        ) => Some((
            "TrigEqBoundCert",
            format!(
                "checkTrigCosEq ({}) ({})",
                fmt_rat(target),
                fmt_opt_pair(point.as_ref())
            ),
        )),
        _ => None,
    }
}

fn encode_limit_subst_step(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::TrigCosBound { target },
            Conclusion::TrigCosGeResult {
                always_holds,
                point,
            },
            Witness::TrigCosGeQ { .. },
        ) => Some((
            "TrigEqBoundCert",
            format!(
                "checkTrigCosGe ({}) {} ({})",
                fmt_rat(target),
                if *always_holds { "true" } else { "false" },
                fmt_opt_pair(point.as_ref())
            ),
        )),
        (
            CertExpr::RationalLimit {
                num,
                den,
                target: RatLimitTarget::Finite { x0 },
            },
            Conclusion::LimitLhopitalValue { value },
            Witness::LimitStepQ { q, r },
        ) => Some((
            "LimitStepCert",
            format!(
                "checkLimitLhopitalStep {} {} {} {} ({}) ({})",
                fmt_poly(num),
                fmt_poly(den),
                fmt_poly(q),
                fmt_poly(r),
                fmt_rat(x0),
                fmt_rat(value)
            ),
        )),
        (
            CertExpr::PolyEqStep { lhs, rhs },
            Conclusion::SubstRootsVerified { roots },
            Witness::SubstCheckQ { .. },
        ) => Some((
            "SubstCert",
            format!(
                "checkSubstRoots {} {} {}",
                fmt_poly(lhs),
                fmt_poly(rhs),
                fmt_poly(roots)
            ),
        )),
        _ => None,
    }
}

fn fmt_eq_op(op: &EqStepOpSpec) -> String {
    match op {
        EqStepOpSpec::AddPoly { delta } => format!("EqStepOp.addPoly {}", fmt_poly(delta)),
        EqStepOpSpec::ScaleConst { factor } => {
            format!("EqStepOp.scaleConst ({})", fmt_rat(factor))
        }
    }
}

fn fmt_ineq_op(op: &IneqStepOpSpec) -> String {
    match op {
        IneqStepOpSpec::AddPoly { delta } => format!("IneqStepOp.addPoly {}", fmt_poly(delta)),
        IneqStepOpSpec::ScaleConst { factor } => {
            format!("IneqStepOp.scaleConst ({})", fmt_rat(factor))
        }
    }
}

fn fmt_ineq_dir(rel: CertRelOp) -> &'static str {
    match rel {
        CertRelOp::Lt => ".lt",
        CertRelOp::Le => ".le",
        CertRelOp::Gt => ".gt",
        CertRelOp::Ge => ".ge",
    }
}

fn fmt_inj_map(map: &InjectiveMapSpec) -> String {
    match map {
        InjectiveMapSpec::Affine { a, b } => {
            format!("InjectiveMap.affine ({}) ({})", fmt_rat(a), fmt_rat(b))
        }
        InjectiveMapSpec::Cube => "InjectiveMap.cube".to_owned(),
    }
}

fn fmt_imp_op(op: &ImplicationOpSpec) -> String {
    match op {
        ImplicationOpSpec::SquareBothSides => "ImplicationOp.squareBothSides".to_owned(),
        ImplicationOpSpec::MultiplyPoly { factor } => {
            format!("ImplicationOp.multiplyPoly {}", fmt_poly(factor))
        }
    }
}

fn fmt_opt_pair(pair: Option<&(CertRat, CertRat)>) -> String {
    match pair {
        None => "none".to_owned(),
        Some((a, b)) => format!("some ({}, {})", fmt_rat(a), fmt_rat(b)),
    }
}
