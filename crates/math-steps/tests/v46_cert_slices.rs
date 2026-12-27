//! End-to-end v4.6 slices: LU/nullspace, polynomial ODE, Taylor expansion, vector algebra,
//! and polynomial Laplace solved by `math-core`, rendered across all 8 locales, and replayed
//! through `math-cert-legacy`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, Verdict, Witness, verify_certificate_json,
};
use math_core::ast::{Answer, Expr, MethodId, Opts};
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

fn solve_expr_all_locales(expr: &Expr, opts: &Opts) -> Answer {
    let (solution, report) = solve_with_report(expr, opts).unwrap();
    assert!(report.passed(), "{expr:?}: {report:?}");
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    solution.answer
}

fn solve_proto_all_locales(proto: &str, opts: &Opts) -> Answer {
    let expr = to_expr(&parse_protocol(proto).unwrap()).unwrap();
    solve_expr_all_locales(&expr, opts)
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
fn lu_and_nullspace_slices_render_all_locales_and_verify_certs() {
    let ans_lu = solve_proto_all_locales(
        "{lu({mat({mat_row({4},{3})},{mat_row({6},{3})})})}",
        &Opts::new(),
    );
    assert!(matches!(ans_lu, Answer::Expr(_)));
    let mat_a = vec![vec![r(4, 1), r(3, 1)], vec![r(6, 1), r(3, 1)]];
    verify_json(
        CertExpr::Matrix {
            rows: mat_a.clone(),
        },
        Conclusion::MatrixLuDecomp {
            p_mat: vec![vec![r(1, 1), r(0, 1)], vec![r(0, 1), r(1, 1)]],
            l_mat: vec![vec![r(1, 1), r(0, 1)], vec![r(3, 2), r(1, 1)]],
            u_mat: vec![vec![r(4, 1), r(3, 1)], vec![r(0, 1), r(-3, 2)]],
        },
        Witness::MatrixDecompQ { matrix: mat_a },
    );

    let ans_ns = solve_proto_all_locales(
        "{nullspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}",
        &Opts::new(),
    );
    assert!(matches!(ans_ns, Answer::Expr(_)));
    let mat_ns = vec![vec![r(1, 1), r(2, 1)], vec![r(2, 1), r(4, 1)]];
    verify_json(
        CertExpr::Matrix {
            rows: mat_ns.clone(),
        },
        Conclusion::MatrixNullspaceVec {
            vector: vec![r(-2, 1), r(1, 1)],
        },
        Witness::MatrixDecompQ { matrix: mat_ns },
    );
}

#[test]
fn ode_and_taylor_slices_render_all_locales_and_verify_certs() {
    let ans_ode = solve_proto_all_locales("{derivation_diff({x},{y})+y=x+1}", &Opts::new());
    assert!(!matches!(ans_ode, Answer::NoSolution { .. }));
    verify_json(
        CertExpr::OdeLinearConst {
            a2: r(0, 1),
            a1: r(1, 1),
            a0: r(1, 1),
            forcing: vec![r(1, 1), r(1, 1)],
            ic: None,
        },
        Conclusion::OdePolySolution {
            solution_coeffs: vec![r(0, 1), r(1, 1)],
        },
        Witness::OdePolyQ {
            solution_coeffs: vec![r(0, 1), r(1, 1)],
        },
    );

    let ans_taylor = solve_proto_all_locales("{taylor({x^3+2*x^2-x+5},{x},{1},{3})}", &Opts::new());
    assert!(matches!(ans_taylor, Answer::Expr(_)));
    verify_json(
        CertExpr::TaylorPoly {
            poly: vec![r(5, 1), r(-1, 1), r(2, 1), r(1, 1)],
            x0: r(1, 1),
        },
        Conclusion::TaylorCoeffs {
            coeffs: vec![r(7, 1), r(6, 1), r(5, 1), r(1, 1)],
        },
        Witness::TaylorPolyQ {
            coeffs: vec![r(7, 1), r(6, 1), r(5, 1), r(1, 1)],
        },
    );
}

#[test]
fn vector_and_laplace_slices_render_all_locales_and_verify_certs() {
    let vec_opts = Opts::new().with_method(MethodId::VectorOps);
    let u_mat = Expr::matrix(vec![vec![Expr::int(1), Expr::int(2), Expr::int(3)]]);
    let v_mat = Expr::matrix(vec![vec![Expr::int(4), Expr::int(5), Expr::int(6)]]);
    let ans_dot = solve_expr_all_locales(&Expr::mul(vec![u_mat, v_mat]), &vec_opts);
    assert_eq!(ans_dot, Answer::Expr(Expr::int(32)));
    let u = vec![r(1, 1), r(2, 1), r(3, 1)];
    let v = vec![r(4, 1), r(5, 1), r(6, 1)];
    verify_json(
        CertExpr::VectorPair {
            u: u.clone(),
            v: v.clone(),
        },
        Conclusion::VectorDotValue { value: r(32, 1) },
        Witness::VectorAlgebraQ {
            u: u.clone(),
            v: v.clone(),
        },
    );
    verify_json(
        CertExpr::VectorPair {
            u: u.clone(),
            v: v.clone(),
        },
        Conclusion::VectorCross3Value {
            vector: vec![r(-3, 1), r(6, 1), r(-3, 1)],
        },
        Witness::VectorAlgebraQ { u, v },
    );

    let ans_lap = solve_proto_all_locales("{laplace({t^2},{t},{s})}", &Opts::new());
    assert!(matches!(ans_lap, Answer::Expr(_)));
    verify_json(
        CertExpr::LaplacePoly {
            time_poly: vec![r(0, 1), r(0, 1), r(1, 1)],
        },
        Conclusion::LaplacePolyCoeffs {
            laplace_coeffs: vec![r(0, 1), r(0, 1), r(2, 1)],
        },
        Witness::LaplacePolyQ {
            time_poly: vec![r(0, 1), r(0, 1), r(1, 1)],
        },
    );
}
