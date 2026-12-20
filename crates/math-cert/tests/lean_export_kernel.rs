//! Integration tests for the deterministic Lean 4 proof-certificate exporter (`v5.2.0`).
//!
//! When `RUSTMATH_LEAN_BIN` and `RUSTMATH_LEAN_PATH` are set in the environment, exported `.lean`
//! theorems are also independently typechecked by the Lean 4 kernel (`by decide`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, FuncFeatureKind, RatLimitTarget, Witness, export_certificate_lean,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn envelope(
    problem: CertExpr,
    targets: Vec<String>,
    base_set: BaseSet,
    conclusion: Conclusion,
    witness: Witness,
) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets,
            base_set,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness: Completeness::Complete,
        },
        witness,
    }
}

fn maybe_check_with_lean_kernel(name: &str, lean_source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_export_{name}.lean"));
    std::fs::write(&tmp, lean_source).unwrap();
    let output = std::process::Command::new(&bin)
        .env("LEAN_PATH", &path)
        .arg(&tmp)
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        output.status.success(),
        "Lean 4 kernel rejected exported theorem `{name}`:\n{lean_source}\nstderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn poly_binomial_case() -> (&'static str, CertificateEnvelope) {
    let x = || CertExpr::Var {
        name: "x".to_owned(),
    };
    let lhs = CertExpr::Pow {
        base: Box::new(CertExpr::Add {
            left: Box::new(x()),
            right: Box::new(CertExpr::Rat { value: r(1, 1) }),
        }),
        exp: 2,
    };
    let rhs = CertExpr::Add {
        left: Box::new(CertExpr::Add {
            left: Box::new(CertExpr::Pow {
                base: Box::new(x()),
                exp: 2,
            }),
            right: Box::new(CertExpr::Mul {
                left: Box::new(CertExpr::Rat { value: r(2, 1) }),
                right: Box::new(x()),
            }),
        }),
        right: Box::new(CertExpr::Rat { value: r(1, 1) }),
    };
    let env = envelope(
        CertExpr::Eq {
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
        },
        vec!["x".to_owned()],
        BaseSet::Rationals,
        Conclusion::Identity { lhs, rhs },
        Witness::PolyIdentityQ {
            coeffs: vec![r(1, 1), r(2, 1), r(1, 1)],
        },
    );
    ("poly_binomial_id", env)
}

fn series_and_calc_cases() -> Vec<(&'static str, CertificateEnvelope)> {
    vec![
        (
            "geo_series_alt",
            envelope(
                CertExpr::GeoSeries {
                    first_term: r(3, 1),
                    ratio: r(-1, 3),
                },
                Vec::new(),
                BaseSet::Reals,
                Conclusion::GeoSeriesSum { sum: r(9, 4) },
                Witness::GeoSeriesQ {
                    first_term: r(3, 1),
                    ratio: r(-1, 3),
                },
            ),
        ),
        (
            "faulhaber_squares",
            envelope(
                CertExpr::FinitePolySum {
                    term_poly: vec![r(0, 1), r(0, 1), r(1, 1)],
                    start: 0,
                    count: 100,
                },
                Vec::new(),
                BaseSet::Reals,
                Conclusion::FiniteSumValue {
                    total: r(328_350, 1),
                },
                Witness::FiniteSumQ {
                    telescoping_poly: vec![r(0, 1), r(1, 6), r(-1, 2), r(1, 3)],
                },
            ),
        ),
        (
            "ode_linear_poly",
            envelope(
                CertExpr::OdeLinearConst {
                    a2: r(0, 1),
                    a1: r(1, 1),
                    a0: r(1, 1),
                    forcing: vec![r(0, 1), r(1, 1)],
                    ic: Some((r(1, 1), r(0, 1))),
                },
                Vec::new(),
                BaseSet::Reals,
                Conclusion::OdePolySolution {
                    solution_coeffs: vec![r(-1, 1), r(1, 1)],
                },
                Witness::OdePolyQ {
                    solution_coeffs: vec![r(-1, 1), r(1, 1)],
                },
            ),
        ),
    ]
}

fn analysis_export_cases() -> Vec<(&'static str, CertificateEnvelope)> {
    vec![
        (
            "cubic_local_min",
            envelope(
                CertExpr::PolyFunction {
                    poly: vec![r(0, 1), r(-3, 1), r(0, 1), r(1, 1)],
                },
                Vec::new(),
                BaseSet::Reals,
                Conclusion::FuncFeaturePoint {
                    x0: r(1, 1),
                    y0: r(-2, 1),
                    feature_kind: FuncFeatureKind::LocalMin,
                },
                Witness::FuncExtremaQ { x0: r(1, 1) },
            ),
        ),
        (
            "rat_limit_hole",
            envelope(
                CertExpr::RationalLimit {
                    num: vec![r(-4, 1), r(0, 1), r(1, 1)],
                    den: vec![r(-2, 1), r(1, 1)],
                    target: RatLimitTarget::Finite { x0: r(2, 1) },
                },
                Vec::new(),
                BaseSet::Reals,
                Conclusion::RatLimitValue { value: r(4, 1) },
                Witness::RatLimitQ {
                    multiplicity: 1,
                    reduced_num: vec![r(2, 1), r(1, 1)],
                    reduced_den: vec![r(1, 1)],
                },
            ),
        ),
        (
            "laplace_quad",
            envelope(
                CertExpr::LaplacePoly {
                    time_poly: vec![r(3, 1), r(-2, 1), r(1, 1)],
                },
                Vec::new(),
                BaseSet::Reals,
                Conclusion::LaplacePolyCoeffs {
                    laplace_coeffs: vec![r(3, 1), r(-2, 1), r(2, 1)],
                },
                Witness::LaplacePolyQ {
                    time_poly: vec![r(3, 1), r(-2, 1), r(1, 1)],
                },
            ),
        ),
    ]
}

#[test]
fn exported_certificates_are_deterministic_and_verify_in_lean_kernel() {
    let mut cases = vec![poly_binomial_case()];
    cases.extend(series_and_calc_cases());
    cases.extend(analysis_export_cases());
    for (name, env) in cases {
        let src1 = export_certificate_lean(&env, name, &Budget::default()).unwrap();
        let src2 = export_certificate_lean(&env, name, &Budget::default()).unwrap();
        assert_eq!(src1, src2, "export must be byte-deterministic");
        assert!(src1.contains(&format!("theorem {name}")));
        assert!(src1.contains(":= by decide"));
        maybe_check_with_lean_kernel(name, &src1);
    }
}

#[test]
fn exporter_refuses_forged_certificate_and_invalid_identifier() {
    let forged = envelope(
        CertExpr::GeoSeries {
            first_term: r(3, 1),
            ratio: r(-1, 3),
        },
        Vec::new(),
        BaseSet::Reals,
        Conclusion::GeoSeriesSum { sum: r(10, 4) },
        Witness::GeoSeriesQ {
            first_term: r(3, 1),
            ratio: r(-1, 3),
        },
    );
    assert_eq!(
        export_certificate_lean(&forged, "bad_sum", &Budget::default()),
        Err(CertError::NonCanonicalRational)
    );
    let valid = envelope(
        CertExpr::GeoSeries {
            first_term: r(3, 1),
            ratio: r(-1, 3),
        },
        Vec::new(),
        BaseSet::Reals,
        Conclusion::GeoSeriesSum { sum: r(9, 4) },
        Witness::GeoSeriesQ {
            first_term: r(3, 1),
            ratio: r(-1, 3),
        },
    );
    assert_eq!(
        export_certificate_lean(&valid, "123-bad", &Budget::default()),
        Err(CertError::MalformedEnvelope("invalid_lean_identifier"))
    );
}
