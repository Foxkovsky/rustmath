//! Conformance tests for Micro-TCB Routes #31-#44 completing 46/46 `Obligation` family coverage:
//! `EqStepQ`, `IneqStepQ`, `DomainFilterQ`, `PolyOutcomeQ`, `InjectiveStepQ`, `LinearSysStepQ`,
//! `DerivStepQ`, `IntegralIbpQ`, `IntegralUSubstQ`, `FtcBarQ`, `OdeStepQ`, `ImplicationStepQ`,
//! `TrigCosEqQ`, `TrigCosGeQ`, `LimitStepQ`, and `SubstCheckQ`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertRelOp, CertificateEnvelope,
    Claim, Completeness, Conclusion, DerivStepKind, EqStepOpSpec, ImplicationOpSpec,
    IneqStepOpSpec, InjectiveMapSpec, PolyOutcomeKind, RatLimitTarget, RowOpSpec, Verdict, Witness,
    verify_certificate_json,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn run_json(
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
    completeness: Completeness,
) -> Result<Verdict, CertError> {
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion,
        completeness,
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness,
    };
    let json = serde_json::to_string(&env).unwrap();
    verify_certificate_json(&json, &claim, &Budget::default())
}

#[test]
fn eq_step_route_accepts_add_and_rejects_zero_scale() {
    assert_eq!(
        run_json(
            CertExpr::PolyEqStep {
                lhs: vec![r(-3, 1), r(2, 1)],
                rhs: vec![r(5, 1), r(1, 1)],
            },
            Conclusion::EqStepResult {
                lhs_after: vec![r(0, 1), r(1, 1)],
                rhs_after: vec![r(8, 1)],
            },
            Witness::EqStepQ {
                op_spec: EqStepOpSpec::AddPoly {
                    delta: vec![r(3, 1), r(-1, 1)],
                },
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::PolyEqStep {
                lhs: vec![r(1, 1)],
                rhs: vec![r(2, 1)],
            },
            Conclusion::EqStepResult {
                lhs_after: Vec::new(),
                rhs_after: Vec::new(),
            },
            Witness::EqStepQ {
                op_spec: EqStepOpSpec::ScaleConst { factor: r(0, 1) },
            },
            Completeness::Complete,
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn ineq_step_route_flips_on_negative_scale_and_rejects_unflipped() {
    let prob = CertExpr::PolyIneqStep {
        rel: CertRelOp::Lt,
        lhs: vec![r(0, 1), r(-2, 1)],
        rhs: vec![r(4, 1)],
    };
    let wit = Witness::IneqStepQ {
        op_spec: IneqStepOpSpec::ScaleConst { factor: r(-1, 1) },
    };
    assert_eq!(
        run_json(
            prob.clone(),
            Conclusion::IneqStepResult {
                rel_after: CertRelOp::Gt,
                lhs_after: vec![r(0, 1), r(2, 1)],
                rhs_after: vec![r(-4, 1)],
            },
            wit.clone(),
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            prob,
            Conclusion::IneqStepResult {
                rel_after: CertRelOp::Lt,
                lhs_after: vec![r(0, 1), r(2, 1)],
                rhs_after: vec![r(-4, 1)],
            },
            wit,
            Completeness::Complete,
        ),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn domain_filter_and_poly_outcome_routes() {
    assert_eq!(
        run_json(
            CertExpr::DomainFilterProblem {
                guards: vec![vec![r(-2, 1), r(1, 1)]],
                candidates: vec![r(1, 1), r(2, 1), r(3, 1)],
            },
            Conclusion::DomainFilterResult {
                kept: vec![r(1, 1), r(3, 1)],
                discarded: vec![r(2, 1)],
            },
            Witness::DomainFilterQ {
                kept: vec![r(1, 1), r(3, 1)],
                discarded: vec![r(2, 1)],
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::PolyEqStep {
                lhs: vec![r(3, 1), r(1, 1)],
                rhs: vec![r(7, 1), r(1, 1)],
            },
            Conclusion::PolyOutcome {
                outcome: PolyOutcomeKind::NoSolution,
            },
            Witness::PolyOutcomeQ {
                kind: PolyOutcomeKind::NoSolution,
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn injective_cube_and_linear_sys_step_routes() {
    assert_eq!(
        run_json(
            CertExpr::InjectiveEval {
                lhs: r(-3, 1),
                rhs: r(-3, 1),
            },
            Conclusion::InjectivePair {
                f_lhs: r(-27, 1),
                f_rhs: r(-27, 1),
            },
            Witness::InjectiveStepQ {
                map_spec: InjectiveMapSpec::Cube,
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    let a_after = vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-2, 1)]];
    let b_after = vec![r(5, 1), r(-4, 1)];
    assert_eq!(
        run_json(
            CertExpr::LinearSysRowOp {
                a_before: vec![vec![r(1, 1), r(2, 1)], vec![r(3, 1), r(4, 1)]],
                b_before: vec![r(5, 1), r(11, 1)],
                op_spec: RowOpSpec::AddMul {
                    src: 0,
                    dst: 1,
                    factor: r(-3, 1),
                },
            },
            Conclusion::LinearSysTransformed {
                a_after: a_after.clone(),
                b_after: b_after.clone(),
            },
            Witness::LinearSysStepQ { a_after, b_after },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn deriv_chain_ibp_and_usubst_step_routes() {
    assert_eq!(
        run_json(
            CertExpr::PolyPair {
                f: vec![r(0, 1), r(0, 1), r(1, 1)],
                g: vec![r(1, 1), r(2, 1)],
            },
            Conclusion::DerivStepResult {
                derivative: vec![r(4, 1), r(8, 1)],
            },
            Witness::DerivStepQ {
                kind: DerivStepKind::ChainRule,
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::PolyPair {
                f: vec![r(0, 1), r(1, 1)],
                g: vec![r(0, 1), r(2, 1)],
            },
            Conclusion::IbpStepResult {
                remainder: vec![r(0, 1), r(0, 1), r(1, 1)],
            },
            Witness::IntegralIbpQ {
                v: vec![r(0, 1), r(0, 1), r(1, 1)],
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::PolyFunction {
                poly: vec![r(6, 1), r(24, 1), r(24, 1)],
            },
            Conclusion::USubstResult {
                antideriv: vec![r(1, 1), r(6, 1), r(12, 1), r(8, 1)],
            },
            Witness::IntegralUSubstQ {
                outer_f: vec![r(0, 1), r(0, 1), r(0, 1), r(1, 1)],
                inner_g: vec![r(1, 1), r(2, 1)],
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn ftc_bar_ode_step_and_lhopital_limit_step_routes() {
    assert_eq!(
        run_json(
            CertExpr::PolyArea {
                poly: vec![r(1, 1), r(-2, 1), r(3, 1)],
                lower: r(0, 1),
                upper: r(2, 1),
            },
            Conclusion::FtcBarResult {
                fa: r(0, 1),
                fb: r(6, 1),
                total: r(6, 1),
            },
            Witness::FtcBarQ {
                antideriv: vec![r(0, 1), r(1, 1), r(-1, 1), r(1, 1)],
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::PolyPair {
                f: Vec::new(),
                g: vec![r(0, 1), r(2, 1)],
            },
            Conclusion::OdeStepVerified,
            Witness::OdeStepQ {
                mu: vec![r(1, 1)],
                y: vec![r(0, 1), r(0, 1), r(1, 1)],
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::RationalLimit {
                num: vec![r(-4, 1), r(0, 1), r(1, 1)],
                den: vec![r(-2, 1), r(1, 1)],
                target: RatLimitTarget::Finite { x0: r(2, 1) },
            },
            Conclusion::LimitLhopitalValue { value: r(4, 1) },
            Witness::LimitStepQ {
                q: vec![r(2, 1), r(1, 1)],
                r: vec![r(1, 1)],
            },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn trig_cos_eq_and_ineq_bound_routes() {
    assert_eq!(
        run_json(
            CertExpr::TrigCosBound { target: r(5, 4) },
            Conclusion::TrigCosEqResult { point: None },
            Witness::TrigCosEqQ { point: None },
            Completeness::Complete,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::TrigCosBound { target: r(1, 2) },
            Conclusion::TrigCosGeResult {
                always_holds: false,
                point: Some((r(3, 5), r(4, 5))),
            },
            Witness::TrigCosGeQ {
                point: Some((r(3, 5), r(4, 5))),
            },
            Completeness::SoundOnly,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            CertExpr::TrigCosBound { target: r(1, 2) },
            Conclusion::TrigCosGeResult {
                always_holds: false,
                point: Some((r(3, 5), r(4, 5))),
            },
            Witness::TrigCosGeQ {
                point: Some((r(3, 5), r(4, 5))),
            },
            Completeness::Complete,
        ),
        Err(CertError::CompletenessUnproved)
    );
}

#[test]
fn implication_and_subst_routes_enforce_sound_only_completeness() {
    let imp_prob = CertExpr::PolyEqStep {
        lhs: vec![r(1, 1), r(1, 1)],
        rhs: vec![r(3, 1)],
    };
    let imp_conc = Conclusion::ImplicationResult {
        lhs_after: vec![r(1, 1), r(2, 1), r(1, 1)],
        rhs_after: vec![r(9, 1)],
    };
    let imp_wit = Witness::ImplicationStepQ {
        op_spec: ImplicationOpSpec::SquareBothSides,
    };
    assert_eq!(
        run_json(
            imp_prob.clone(),
            imp_conc.clone(),
            imp_wit.clone(),
            Completeness::SoundOnly
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(imp_prob, imp_conc, imp_wit, Completeness::Complete),
        Err(CertError::CompletenessUnproved)
    );

    let sub_prob = CertExpr::PolyEqStep {
        lhs: vec![r(-1, 1), r(0, 1), r(1, 1)],
        rhs: Vec::new(),
    };
    let roots = vec![r(-1, 1), r(1, 1)];
    assert_eq!(
        run_json(
            sub_prob.clone(),
            Conclusion::SubstRootsVerified {
                roots: roots.clone(),
            },
            Witness::SubstCheckQ {
                roots: roots.clone(),
            },
            Completeness::SoundOnly,
        ),
        Ok(Verdict::Accepted)
    );
    assert_eq!(
        run_json(
            sub_prob,
            Conclusion::SubstRootsVerified {
                roots: roots.clone(),
            },
            Witness::SubstCheckQ { roots },
            Completeness::Complete,
        ),
        Err(CertError::CompletenessUnproved)
    );
}

#[test]
fn one_cosine_point_does_not_prove_all_solutions() {
    let point = Some((r(0, 1), r(1, 1)));
    for (strength, expected) in [
        (Completeness::SoundOnly, Ok(Verdict::Accepted)),
        (Completeness::Complete, Err(CertError::CompletenessUnproved)),
    ] {
        assert_eq!(
            run_json(
                CertExpr::TrigCosBound { target: r(0, 1) },
                Conclusion::TrigCosEqResult {
                    point: point.clone()
                },
                Witness::TrigCosEqQ {
                    point: point.clone()
                },
                strength
            ),
            expected
        );
    }
}
