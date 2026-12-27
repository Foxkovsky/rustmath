//! End-to-end v4.4 slice: polynomial derivatives & FTC integrals -> 8-locale steps -> Micro-TCB replay.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, Verdict, Witness, verify_certificate_json,
};
use math_core::ast::{Answer, Expr, to_expr};
use math_core::parser::parse_protocol;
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

fn rat(n: i64) -> CertExpr {
    CertExpr::Rat {
        value: CertRat::from_int(n),
    }
}

fn var_x() -> CertExpr {
    CertExpr::Var {
        name: "x".to_owned(),
    }
}

fn add(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn sub(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn mul(l: CertExpr, r: CertExpr) -> CertExpr {
    CertExpr::Mul {
        left: Box::new(l),
        right: Box::new(r),
    }
}

fn pow(base: CertExpr, exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(base),
        exp,
    }
}

fn solve_and_render_all_locales(protocol: &str, opts: &Opts) -> Answer {
    let parsed = parse_protocol(protocol).unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, opts).unwrap();
    assert!(report.passed(), "{protocol}: {report:?}");
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    solution.answer
}

#[test]
fn polynomial_derivative_slice_renders_all_locales_and_verifies_cert() {
    let _ = solve_and_render_all_locales("{derivation_diff({x},{x^3-3*x^2+5})}", &Opts::new());
    let poly = add(sub(pow(var_x(), 3), mul(rat(3), pow(var_x(), 2))), rat(5));
    let deriv_claim = Claim {
        problem: poly,
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::PolyDerivative {
            order: 1,
            derivative: sub(mul(rat(3), pow(var_x(), 2)), mul(rat(6), var_x())),
        },
        completeness: Completeness::Complete,
    };
    let deriv_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: deriv_claim.clone(),
        witness: Witness::PolyDerivQ {
            input_coeffs: vec![
                CertRat::from_int(5),
                CertRat::from_int(0),
                CertRat::from_int(-3),
                CertRat::from_int(1),
            ],
            deriv_coeffs: vec![
                CertRat::from_int(0),
                CertRat::from_int(-6),
                CertRat::from_int(3),
            ],
        },
    };
    let deriv_json = serde_json::to_string(&deriv_env).unwrap();
    assert_eq!(
        verify_certificate_json(&deriv_json, &deriv_claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}

#[test]
fn polynomial_definite_integral_slice_renders_all_locales_and_verifies_ftc_cert() {
    let def_ans =
        solve_and_render_all_locales("{integral_def({0},{2},{3*x^2-2*x+1},{x})}", &Opts::new());
    assert_eq!(def_ans, Answer::Expr(Expr::int(6)));
    let integrand = add(
        sub(mul(rat(3), pow(var_x(), 2)), mul(rat(2), var_x())),
        rat(1),
    );
    let def_claim = Claim {
        problem: integrand,
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::PolyDefiniteIntegral {
            lower: CertRat::from_int(0),
            upper: CertRat::from_int(2),
            value: CertRat::from_int(6),
        },
        completeness: Completeness::Complete,
    };
    let def_env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: def_claim.clone(),
        witness: Witness::PolyIntegralQ {
            integrand_coeffs: vec![
                CertRat::from_int(1),
                CertRat::from_int(-2),
                CertRat::from_int(3),
            ],
            antideriv_coeffs: vec![
                CertRat::from_int(0),
                CertRat::from_int(1),
                CertRat::from_int(-1),
                CertRat::from_int(1),
            ],
        },
    };
    let def_json = serde_json::to_string(&def_env).unwrap();
    assert_eq!(
        verify_certificate_json(&def_json, &def_claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}
