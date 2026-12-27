//! End-to-end v4.3 slice: polynomial Euclidean division -> 8-locale steps -> Micro-TCB replay.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertificateEnvelope, Claim,
    Completeness, Conclusion, Verdict, Witness, verify_certificate_json,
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

struct PolyDivCase {
    protocol: &'static str,
    dividend: CertExpr,
    divisor: CertExpr,
    quotient: CertExpr,
    remainder: CertExpr,
    divisor_coeffs: Vec<CertRat>,
    quotient_coeffs: Vec<CertRat>,
    remainder_coeffs: Vec<CertRat>,
}

fn assert_solves_and_renders_all_locales(protocol: &str) {
    let parsed = parse_protocol(protocol).unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::new()).unwrap();
    assert!(report.passed(), "{protocol}: {report:?}");
    assert!(matches!(solution.answer, Answer::Expr(_)));
    assert!(
        solution
            .steps
            .iter()
            .any(|s| s.rule.as_str() == "poly_long_division"
                || matches!(&s.after, Expr::Add(_) | Expr::Mul(_) | Expr::Pow(_, _))),
        "expected non-trivial derivation for {protocol}"
    );
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
}

fn verify_poly_div_slice(case: PolyDivCase) {
    assert_solves_and_renders_all_locales(case.protocol);
    let claim = Claim {
        problem: CertExpr::Div {
            num: Box::new(case.dividend),
            den: Box::new(case.divisor.clone()),
        },
        targets: vec!["x".to_owned()],
        base_set: BaseSet::Rationals,
        domain_restrictions: vec![CertExpr::Neq {
            lhs: Box::new(case.divisor),
            rhs: Box::new(rat(0)),
        }],
        assumptions: Vec::new(),
        conclusion: Conclusion::PolyDivision {
            quotient: case.quotient,
            remainder: case.remainder,
        },
        completeness: Completeness::Complete,
    };
    let mut env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::PolyDivQ {
            divisor_coeffs: case.divisor_coeffs,
            quotient_coeffs: case.quotient_coeffs,
            remainder_coeffs: case.remainder_coeffs,
        },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
    if let Witness::PolyDivQ {
        ref mut remainder_coeffs,
        ..
    } = env.witness
    {
        remainder_coeffs.push(CertRat::from_int(7));
    }
    let forged = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&forged, &claim, &Budget::default()),
        Err(CertError::ConclusionMismatch)
    );
}

#[test]
fn poly_div_slices_render_all_locales_and_verify_euclidean_certificates() {
    // (x^3 + 2x^2 - 5x + 1) / (x - 1) = x^2 + 3x - 2 + (-1)/(x - 1)
    let dividend = add(
        sub(
            add(pow(var_x(), 3), mul(rat(2), pow(var_x(), 2))),
            mul(rat(5), var_x()),
        ),
        rat(1),
    );
    let divisor = sub(var_x(), rat(1));
    let quotient = sub(add(pow(var_x(), 2), mul(rat(3), var_x())), rat(2));
    verify_poly_div_slice(PolyDivCase {
        protocol: "{frac({x^3+2*x^2-5*x+1},{x-1})}",
        dividend,
        divisor: divisor.clone(),
        quotient,
        remainder: rat(-1),
        divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
        quotient_coeffs: vec![
            CertRat::from_int(-2),
            CertRat::from_int(3),
            CertRat::from_int(1),
        ],
        remainder_coeffs: vec![CertRat::from_int(-1)],
    });

    // Exact division: (x^3 - 1) / (x - 1) = x^2 + x + 1, R = 0
    verify_poly_div_slice(PolyDivCase {
        protocol: "{frac({x^3-1},{x-1})}",
        dividend: sub(pow(var_x(), 3), rat(1)),
        divisor,
        quotient: add(add(pow(var_x(), 2), var_x()), rat(1)),
        remainder: rat(0),
        divisor_coeffs: vec![CertRat::from_int(-1), CertRat::from_int(1)],
        quotient_coeffs: vec![
            CertRat::from_int(1),
            CertRat::from_int(1),
            CertRat::from_int(1),
        ],
        remainder_coeffs: Vec::new(),
    });
}
