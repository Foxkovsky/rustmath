//! End-to-end v4.5/v4.7 slices: complex arithmetic, combinatorics, number theory, and conics
//! solved by `math-core`, rendered across all 8 locales, and replayed through `math-cert-legacy`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertComplex, CertComplexExpr, CertExpr, CertRat,
    CertificateEnvelope, Claim, CombOp, Completeness, Conclusion, ConicCoeffs, ConicFamily,
    Verdict, Witness, verify_certificate_json,
};
use math_core::ast::{Answer, ConicKind, MethodId};
use math_core::{Opts, parse_protocol, solve_with_report, to_expr};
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

fn solve_all_locales(proto: &str, opts: &Opts) -> Answer {
    let expr = to_expr(&parse_protocol(proto).unwrap()).unwrap();
    let (solution, report) = solve_with_report(&expr, opts).unwrap();
    assert!(report.passed(), "{proto}: {report:?}");
    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }
    solution.answer
}

fn verify_json(problem: CertExpr, base_set: BaseSet, conclusion: Conclusion, witness: Witness) {
    let claim = Claim {
        problem,
        targets: Vec::new(),
        base_set,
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
fn complex_and_combinatorics_slices_render_all_locales_and_verify_certs() {
    let ans_c = solve_all_locales("{frac({1+imag({})},{1-imag({})})}", &Opts::new());
    assert!(matches!(ans_c, Answer::Expr(_)));
    let val_i = CertComplex {
        re: CertRat::from_int(0),
        im: CertRat::from_int(1),
    };
    let div_expr = CertComplexExpr::Div {
        num: Box::new(CertComplexExpr::Const {
            value: CertComplex {
                re: CertRat::from_int(1),
                im: CertRat::from_int(1),
            },
        }),
        den: Box::new(CertComplexExpr::Const {
            value: CertComplex {
                re: CertRat::from_int(1),
                im: CertRat::from_int(-1),
            },
        }),
    };
    verify_json(
        CertExpr::ComplexArith { expr: div_expr },
        BaseSet::Complex,
        Conclusion::ComplexValue {
            value: val_i.clone(),
        },
        Witness::ComplexArithQ { value: val_i },
    );

    let ans_comb = solve_all_locales("{choose({10},{3})}", &Opts::new());
    assert_eq!(ans_comb, Answer::Expr(math_core::Expr::int(120)));
    verify_json(
        CertExpr::Combinatorics {
            comb_op: CombOp::Choose,
            n: 10,
            k: 3,
        },
        BaseSet::Integers,
        Conclusion::CombValue {
            decimal: "120".to_owned(),
        },
        Witness::CombinatoricsQ {
            decimal: "120".to_owned(),
        },
    );
}

#[test]
fn number_theory_and_conic_slices_render_all_locales_and_verify_certs() {
    let ans_gcd = solve_all_locales("{gcd({48},{18})}", &Opts::new());
    assert_eq!(ans_gcd, Answer::Expr(math_core::Expr::int(6)));
    verify_json(
        CertExpr::GcdPair { a: 48, b: 18 },
        BaseSet::Integers,
        Conclusion::GcdValue { gcd: 6 },
        Witness::NumberTheoryQ {
            gcd: 6,
            bezout_u: -1,
            bezout_v: 3,
        },
    );

    let conic_opts = Opts::new().with_method(MethodId::ConicClassify);
    let ans_conic = solve_all_locales("{x^2+4*y^2-2*x+16*y+1=0}", &conic_opts);
    let Answer::Conic(props) = ans_conic else {
        panic!("expected Conic answer, got {ans_conic:?}");
    };
    assert_eq!(props.kind, ConicKind::Ellipse);
    let coeffs = ConicCoeffs {
        a: CertRat::from_int(1),
        b: CertRat::from_int(0),
        c: CertRat::from_int(4),
        d: CertRat::from_int(-2),
        e: CertRat::from_int(16),
        f: CertRat::from_int(1),
    };
    verify_json(
        CertExpr::Conic {
            coeffs: coeffs.clone(),
        },
        BaseSet::Reals,
        Conclusion::ConicClass {
            family: ConicFamily::EllipseOrCircle,
            center: Some((CertRat::from_int(1), CertRat::from_int(-2))),
        },
        Witness::ConicCheckQ { coeffs },
    );
}
