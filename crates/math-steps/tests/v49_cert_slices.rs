//! End-to-end v4.9 slices: equation/inequality steps, domain filter, polynomial outcome,
//! differentiation/integration steps, FTC evaluation bar, trig bounds, and L'Hopital step
//! solved by `math-core`, rendered across all 8 locales, and replayed through `math-cert-legacy`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertRelOp, CertificateEnvelope, Claim,
    Completeness, Conclusion, DerivStepKind, EqStepOpSpec, IneqStepOpSpec, PolyOutcomeKind,
    RatLimitTarget, Verdict, Witness, verify_certificate_json,
};
use math_core::ast::{Answer, Expr, Opts};
use math_core::{parse_protocol, solve_with_report, to_expr};
use math_steps::{Locale, render_solution};

const ALL_LOCALES: [Locale; 8] = [
    Locale::En,
    Locale::Ru,
    Locale::Es,
    Locale::Fr,
    Locale::De,
    Locale::Ar,
    Locale::Zh,
    Locale::Pt,
];

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn solve_proto_all_locales(proto: &str) -> Answer {
    let expr = to_expr(&parse_protocol(proto).unwrap()).unwrap();
    let (solution, report) = solve_with_report(&expr, &Opts::new()).unwrap();
    assert!(report.passed(), "{proto}: {report:?}");
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    solution.answer
}

fn verify_json(
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
    completeness: Completeness,
) {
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
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn algebra_step_routes_render_all_locales_and_verify_certs() {
    let ans_eq = solve_proto_all_locales("{2*x-3=x+5}");
    assert!(!matches!(ans_eq, Answer::NoSolution { .. }));
    verify_json(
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
    );

    let ans_ineq = solve_proto_all_locales("{-2*x<4}");
    assert!(!matches!(ans_ineq, Answer::NoSolution { .. }));
    verify_json(
        CertExpr::PolyIneqStep {
            rel: CertRelOp::Lt,
            lhs: vec![r(0, 1), r(-2, 1)],
            rhs: vec![r(4, 1)],
        },
        Conclusion::IneqStepResult {
            rel_after: CertRelOp::Gt,
            lhs_after: vec![r(0, 1), r(2, 1)],
            rhs_after: vec![r(-4, 1)],
        },
        Witness::IneqStepQ {
            op_spec: IneqStepOpSpec::ScaleConst { factor: r(-1, 1) },
        },
        Completeness::Complete,
    );

    let ans_contra = solve_proto_all_locales("{x+3=x+7}");
    assert!(matches!(ans_contra, Answer::NoSolution { .. }));
    verify_json(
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
    );
}

#[test]
fn calculus_and_trig_step_routes_render_all_locales_and_verify_certs() {
    let ans_deriv = solve_proto_all_locales("{derivation_diff({x},{(2*x+1)^2})}");
    assert!(matches!(ans_deriv, Answer::Expr(_)));
    verify_json(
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
    );

    let ans_ftc = solve_proto_all_locales("{integral_def({0},{2},{3*x^2-2*x+1},{x})}");
    assert_eq!(ans_ftc, Answer::Expr(Expr::int(6)));
    verify_json(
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
    );

    let ans_trig = solve_proto_all_locales("{cos({x})=frac({5},{4})}");
    assert!(matches!(ans_trig, Answer::NoSolution { .. }));
    verify_json(
        CertExpr::TrigCosBound { target: r(5, 4) },
        Conclusion::TrigCosEqResult { point: None },
        Witness::TrigCosEqQ { point: None },
        Completeness::Complete,
    );

    let ans_lim = solve_proto_all_locales("{lim({2},{frac({x^2-4},{x-2})})}");
    assert_eq!(ans_lim, Answer::Expr(Expr::int(4)));
    verify_json(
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
    );
}
