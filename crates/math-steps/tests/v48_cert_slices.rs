//! End-to-end v4.7/v4.8 slices: nonlinear polynomial systems, signed-partition geometric area,
//! matrix RREF row steps, cubic function analysis, and rational limits solved by `math-core`,
//! rendered across all 8 locales, and replayed through `math-cert-legacy`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, FuncFeatureKind, MvTerm, RatLimitTarget, RowOpSpec, Verdict, Witness,
    verify_certificate_json,
};
use math_core::ast::{AnalysisMode, Answer, Expr, MethodId, Opts};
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

fn solve_proto_all_locales(proto: &str, opts: &Opts) -> Answer {
    let expr = to_expr(&parse_protocol(proto).unwrap()).unwrap();
    let (solution, report) = solve_with_report(&expr, opts).unwrap();
    assert!(report.passed(), "{proto}: {report:?}");
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    solution.answer
}

fn verify_json(
    completeness: Completeness,
    problem: CertExpr,
    conclusion: Conclusion,
    witness: Witness,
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
fn nonlinear_system_and_area_split_render_all_locales_and_verify_certs() {
    let ans_nl = solve_proto_all_locales(
        "{system({=({x^2+y^2},{25})},{=({x-y},{-1})})}",
        &Opts::new(),
    );
    assert!(!matches!(ans_nl, Answer::NoSolution { .. }));
    let tuples = vec![vec![r(-4, 1), r(-3, 1)], vec![r(3, 1), r(4, 1)]];
    verify_json(
        Completeness::SoundOnly,
        CertExpr::NonlinearPolySystem {
            arity: 2,
            equations: vec![
                vec![
                    term(1, 1, &[2, 0]),
                    term(1, 1, &[0, 2]),
                    term(-25, 1, &[0, 0]),
                ],
                vec![
                    term(1, 1, &[1, 0]),
                    term(-1, 1, &[0, 1]),
                    term(1, 1, &[0, 0]),
                ],
            ],
        },
        Conclusion::NonlinearTuples {
            tuples: tuples.clone(),
        },
        Witness::NonlinearSystemQ { tuples },
    );

    let area_opts = Opts::new().with_method(MethodId::AreaSplitZeros);
    let ans_area = solve_proto_all_locales("{integral_def({-2},{2},{x^3-x},{x})}", &area_opts);
    assert_eq!(ans_area, Answer::Expr(Expr::int(5)));
    verify_json(
        Completeness::Complete,
        CertExpr::PolyArea {
            poly: vec![r(0, 1), r(-1, 1), r(0, 1), r(1, 1)],
            lower: r(-2, 1),
            upper: r(2, 1),
        },
        Conclusion::PolyAreaValue { area: r(5, 1) },
        Witness::PolyAreaSplitQ {
            antideriv: vec![r(0, 1), r(0, 1), r(-1, 2), r(0, 1), r(1, 4)],
            nodes: vec![r(-2, 1), r(-1, 1), r(0, 1), r(1, 1), r(2, 1)],
            signs: vec![false, true, false, true],
        },
    );
}

#[test]
fn matrix_row_step_func_analysis_and_rat_limit_render_all_locales_and_verify_certs() {
    let ans_inv = solve_proto_all_locales(
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})^-1}",
        &Opts::new(),
    );
    assert!(matches!(ans_inv, Answer::Expr(Expr::Matrix(_))));
    let after = vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-2, 1)]];
    verify_json(
        Completeness::Complete,
        CertExpr::MatrixRowOp {
            before: vec![vec![r(1, 1), r(2, 1)], vec![r(3, 1), r(4, 1)]],
            op_spec: RowOpSpec::AddMul {
                src: 0,
                dst: 1,
                factor: r(-3, 1),
            },
        },
        Conclusion::MatrixRowTransformed {
            after: after.clone(),
        },
        Witness::MatrixRowStepQ { after },
    );

    let fa_opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    let ans_fa = solve_proto_all_locales("{x^3-3*x}", &fa_opts);
    assert!(matches!(ans_fa, Answer::FunctionAnalysis(_)));
    verify_json(
        Completeness::Complete,
        CertExpr::PolyFunction {
            poly: vec![r(0, 1), r(-3, 1), r(0, 1), r(1, 1)],
        },
        Conclusion::FuncFeaturePoint {
            x0: r(1, 1),
            y0: r(-2, 1),
            feature_kind: FuncFeatureKind::LocalMin,
        },
        Witness::FuncExtremaQ { x0: r(1, 1) },
    );
}

#[test]
fn rational_limits_render_all_locales_and_verify_certs() {
    let ans_lim_fin = solve_proto_all_locales("{lim({2},{frac({x^2-4},{x-2})})}", &Opts::new());
    assert_eq!(ans_lim_fin, Answer::Expr(Expr::int(4)));
    verify_json(
        Completeness::Complete,
        CertExpr::RationalLimit {
            num: vec![r(-4, 1), r(0, 1), r(1, 1)],
            den: vec![r(-2, 1), r(1, 1)],
            target: RatLimitTarget::Finite { x0: r(2, 1) },
        },
        Conclusion::RatLimitValue { value: r(4, 1) },
        Witness::RatLimitQ {
            multiplicity: 1,
            reduced_num: vec![r(2, 1), r(1, 1)],
            reduced_den: vec![r(1, 1)],
        },
    );

    let ans_lim_inf =
        solve_proto_all_locales("{lim({inf},{frac({3*x^2+5},{2*x^2-x+1})})}", &Opts::new());
    assert_eq!(ans_lim_inf, Answer::Expr(Expr::rat(3, 2)));
    verify_json(
        Completeness::Complete,
        CertExpr::RationalLimit {
            num: vec![r(5, 1), r(0, 1), r(3, 1)],
            den: vec![r(1, 1), r(-1, 1), r(2, 1)],
            target: RatLimitTarget::Infinity,
        },
        Conclusion::RatLimitValue { value: r(3, 2) },
        Witness::RatLimitQ {
            multiplicity: 0,
            reduced_num: Vec::new(),
            reduced_den: Vec::new(),
        },
    );
}
