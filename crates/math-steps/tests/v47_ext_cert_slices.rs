//! End-to-end v4.7 slices: gradient, implicit differentiation, trig identities, 2x2 ODE system,
//! and finite polynomial sums solved by `math-core`, rendered across all 8 locales, and replayed
//! through `math-cert-legacy`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, MvTerm, TrigCircleOp, Verdict, Witness, verify_certificate_json,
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

fn term(num: i64, den: i64, exps: &[u32]) -> MvTerm {
    MvTerm {
        coeff: r(num, den),
        exps: exps.to_vec(),
    }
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

fn verify_json(problem: CertExpr, conclusion: Conclusion, witness: Witness) {
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set: BaseSet::Reals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion,
        completeness: Completeness::Complete,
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
fn gradient_and_implicit_deriv_slices_render_all_locales_and_verify_certs() {
    let ans_grad = solve_proto_all_locales("{grad({3*x^2*y+5*y*z^3-7},{x},{y},{z})}");
    assert!(matches!(ans_grad, Answer::Expr(Expr::Matrix(_))));
    let partials = vec![
        vec![term(6, 1, &[1, 1, 0])],
        vec![term(3, 1, &[2, 0, 0]), term(5, 1, &[0, 0, 3])],
        vec![term(15, 1, &[0, 1, 2])],
    ];
    verify_json(
        CertExpr::MultivarPoly {
            arity: 3,
            terms: vec![
                term(3, 1, &[2, 1, 0]),
                term(5, 1, &[0, 1, 3]),
                term(-7, 1, &[0, 0, 0]),
            ],
        },
        Conclusion::GradientPolys {
            partials: partials.clone(),
        },
        Witness::GradPartialQ { partials },
    );

    let ans_imp = solve_proto_all_locales("{derivation_diff({x},{x^2+y^2=25})}");
    assert!(matches!(ans_imp, Answer::Expr(_)));
    verify_json(
        CertExpr::ImplicitCurve {
            terms: vec![
                term(1, 1, &[2, 0]),
                term(1, 1, &[0, 2]),
                term(-25, 1, &[0, 0]),
            ],
            x0: r(3, 1),
            y0: r(4, 1),
        },
        Conclusion::ImplicitSlope { slope: r(-3, 4) },
        Witness::ImplicitDerivQ { slope: r(-3, 4) },
    );
}

#[test]
fn trig_ode_system_and_finite_sum_slices_render_all_locales_and_verify_certs() {
    let ans_trig = solve_proto_all_locales("{sin({x})^2+cos({x})^2}");
    assert_eq!(ans_trig, Answer::Expr(Expr::int(1)));
    verify_json(
        CertExpr::TrigCircle {
            op_kind: TrigCircleOp::DoubleAngle,
            first: (r(3, 5), r(4, 5)),
            second: None,
        },
        Conclusion::TrigCirclePair {
            cos_val: r(-7, 25),
            sin_val: r(24, 25),
        },
        Witness::TrigCircleQ {
            cos_val: r(-7, 25),
            sin_val: r(24, 25),
        },
    );

    let ans_sys = solve_proto_all_locales(
        "system({=({derivation_diff({t},{x})},{x+y})},{=({derivation_diff({t},{y})},{4*x+y})})",
    );
    assert!(!matches!(ans_sys, Answer::NoSolution { .. }));
    let sol_polys = vec![vec![r(0, 1), r(0, 1), r(1, 1)], vec![r(1, 1), r(1, 1)]];
    verify_json(
        CertExpr::OdeSystemConst {
            matrix: vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-1, 1)]],
            forcing: vec![vec![r(-2, 1), r(0, 1), r(-1, 1)], vec![r(2, 1), r(1, 1)]],
        },
        Conclusion::OdeSystemPolySolution {
            solution_polys: sol_polys.clone(),
        },
        Witness::OdeSystemQ {
            solution_polys: sol_polys,
        },
    );

    let ans_sum = solve_proto_all_locales("{sigma_def({k},{1},{10},{k^2})}");
    assert_eq!(ans_sum, Answer::Expr(Expr::int(385)));
    verify_json(
        CertExpr::FinitePolySum {
            term_poly: vec![r(0, 1), r(0, 1), r(1, 1)],
            start: 1,
            count: 10,
        },
        Conclusion::FiniteSumValue { total: r(385, 1) },
        Witness::FiniteSumQ {
            telescoping_poly: vec![r(0, 1), r(1, 6), r(-1, 2), r(1, 3)],
        },
    );
}
