//! End-to-end v4.6 slice: infinite geometric series -> 8-locale steps -> Micro-TCB replay.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, Verdict, Witness, verify_certificate_json,
};
use math_core::ast::{Answer, ConvergenceVerdict, Expr, MethodId, SymbolId};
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
        other => panic!("expected rational sum, got {other:?}"),
    }
}

#[test]
fn geometric_series_slice_renders_all_locales_and_verifies_cert() {
    // sum_{n=0}^inf 3 * (-1/3)^n = 9/4
    let n = SymbolId::new("n");
    let ratio_expr = Expr::rat(-1, 3);
    let term = Expr::mul(vec![
        Expr::int(3),
        Expr::pow(ratio_expr, Expr::Symbol(n.clone())),
    ]);
    let problem = Expr::sum(term, n, Expr::int(0), Expr::infinity());

    let (solution, report) = solve_with_report(&problem, &Opts::new()).unwrap();
    assert!(report.passed(), "{report:?}");
    assert_eq!(solution.method, MethodId::SeriesConvergence);

    for locale in ALL_LOCALES {
        let rendered = render_solution(&solution, locale).unwrap();
        assert!(!rendered.steps.is_empty() && !rendered.answer.is_empty());
    }

    let Answer::Series(series) = &solution.answer else {
        panic!("expected Answer::Series, got {:?}", solution.answer);
    };
    assert_eq!(series.verdict, ConvergenceVerdict::ConvergesAbsolutely);
    let exact_sum = expr_to_cert_rat(series.sum.as_ref().unwrap());
    assert_eq!(exact_sum, CertRat::new(9, 4));

    let first_term = CertRat::from_int(3);
    let ratio = CertRat::new(-1, 3);
    let claim = Claim {
        problem: CertExpr::GeoSeries {
            first_term: first_term.clone(),
            ratio: ratio.clone(),
        },
        targets: Vec::new(),
        base_set: BaseSet::Rationals,
        domain_restrictions: Vec::new(),
        assumptions: Vec::new(),
        conclusion: Conclusion::GeoSeriesSum { sum: exact_sum },
        completeness: Completeness::Complete,
    };
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: claim.clone(),
        witness: Witness::GeoSeriesQ { first_term, ratio },
    };
    let json = serde_json::to_string(&env).unwrap();
    assert_eq!(
        verify_certificate_json(&json, &claim, &Budget::default()),
        Ok(Verdict::Accepted)
    );
}
