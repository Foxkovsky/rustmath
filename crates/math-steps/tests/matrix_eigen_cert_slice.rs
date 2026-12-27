//! End-to-end v4.5 slice: 3x3 matrix eigendecomposition -> 8-locale steps -> Micro-TCB replay.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, Verdict, Witness, verify_certificate_json,
};
use math_core::ast::{Answer, Expr, MethodId};
use math_core::{Opts, solve_with_report};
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

fn expr_to_cert_rat(expr: &Expr) -> CertRat {
    match expr {
        Expr::Int(v) => CertRat::from_int(v.to_i64().unwrap()),
        Expr::Rat(r) => CertRat::new(r.numer().to_i64().unwrap(), r.denom().to_i64().unwrap()),
        other => panic!("expected rational entry, got {other:?}"),
    }
}

#[test]
fn three_by_three_eigen_slice_renders_all_locales_and_verifies_cert() {
    // 3x3 integer-eigenvalue matrix: [[2, -1, 2], [5, -3, 3], [-1, 0, -2]]
    let raw_rows: [[i64; 3]; 3] = [[2, -1, 2], [5, -3, 3], [-1, 0, -2]];
    let problem = Expr::matrix(
        raw_rows
            .iter()
            .map(|r| r.iter().map(|&v| Expr::int(v)).collect())
            .collect(),
    );
    let opts = Opts::new().with_method(MethodId::MatrixEigen);
    let (solution, report) = solve_with_report(&problem, &opts).unwrap();
    assert!(report.passed(), "{report:?}");

    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }

    let Answer::Eigen(eigen) = &solution.answer else {
        panic!("expected Answer::Eigen, got {:?}", solution.answer);
    };
    assert!(!eigen.pairs.is_empty());

    let cert_rows: Vec<Vec<CertRat>> = raw_rows
        .iter()
        .map(|r| r.iter().map(|&v| CertRat::from_int(v)).collect())
        .collect();
    let mut certified_count = 0usize;
    for pair in &eigen.pairs {
        let lam = expr_to_cert_rat(&pair.eigenvalue);
        for vec_expr in &pair.eigenvectors {
            let v: Vec<CertRat> = vec_expr.iter().map(expr_to_cert_rat).collect();
            let claim = Claim {
                problem: CertExpr::Matrix {
                    rows: cert_rows.clone(),
                },
                targets: Vec::new(),
                base_set: BaseSet::Rationals,
                domain_restrictions: Vec::new(),
                assumptions: Vec::new(),
                conclusion: Conclusion::MatrixEigenpair {
                    eigenvalue: lam.clone(),
                    eigenvector: v,
                },
                completeness: Completeness::SoundOnly,
            };
            let env = CertificateEnvelope {
                version: CERT_VERSION,
                claim: claim.clone(),
                witness: Witness::MatrixEigenQ {
                    matrix: cert_rows.clone(),
                },
            };
            let json = serde_json::to_string(&env).unwrap();
            assert_eq!(
                verify_certificate_json(&json, &claim, &Budget::default()),
                Ok(Verdict::Accepted)
            );
            certified_count += 1;
        }
    }
    assert!(certified_count >= 1);
}
