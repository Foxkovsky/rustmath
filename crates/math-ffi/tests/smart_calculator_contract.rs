//! End-to-end contract tests for variable-free smart step-by-step calculator expressions.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, SolveRequest, SolveResponse, ffi_solve};

const ALL_LOCALES: [LocaleDto; 8] = [
    LocaleDto::En,
    LocaleDto::Ru,
    LocaleDto::Es,
    LocaleDto::Fr,
    LocaleDto::De,
    LocaleDto::Ar,
    LocaleDto::Zh,
    LocaleDto::Pt,
];

fn solve_ok(protocol: &str, locale: LocaleDto) -> SolveResponse {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    });
    assert!(
        resp.ok && resp.verified,
        "solve failed for {protocol} ({locale:?}): {resp:?}"
    );
    resp
}

#[test]
fn irreducible_numeric_transcendentals_return_exact_answer_and_decimal_approximation() {
    let cases = [
        ("{sin({2})+ln({3})}", "≈ 2.00791"),
        ("{sin({1})+cos({2})}", "≈ 0.425324"),
        ("{atan({2})}", "≈ 1.107149"),
        ("{root2({2})+root2({3})}", "≈ 3.146264"),
    ];
    for (protocol, expected_approx) in cases {
        for locale in ALL_LOCALES {
            let resp = solve_ok(protocol, locale);
            assert!(
                resp.alternative_forms.iter().any(|f| f == expected_approx),
                "{protocol} ({locale:?}): expected {expected_approx} in {:?}",
                resp.alternative_forms
            );
            assert!(!resp.alternative_form_spans.is_empty());
        }
    }
}

#[test]
fn numeric_trig_and_hyperbolic_pythagorean_identities_prove_one() {
    for protocol in [
        "{sin({frac({pi},{5})})^2+cos({frac({pi},{5})})^2}",
        "{cosh({1})^2-sinh({1})^2}",
    ] {
        let resp = solve_ok(protocol, LocaleDto::En);
        assert_eq!(resp.answer, "1", "{protocol}");
    }
}

#[test]
fn mixed_arithmetic_percent_and_fractional_power_chains_avoid_teleports() {
    let pct = solve_ok("{120*(1+percent({15}))}", LocaleDto::Ru);
    assert_eq!(pct.answer, "138");
    assert!(
        pct.steps.len() >= 3,
        "percent chain too short: {:?}",
        pct.steps
    );
    assert!(
        pct.steps
            .iter()
            .all(|s| s.rule_id != "kernel_normalize_expr"),
        "unexpected normalize teleport in {:?}",
        pct.steps
    );

    let cont = solve_ok("{frac({1},{1+frac({1},{1+frac({1},{2})})})}", LocaleDto::En);
    assert_eq!(cont.answer, "3/5");
    assert!(
        cont.steps.len() >= 4,
        "continued fraction steps: {:?}",
        cont.steps
    );
    assert!(
        cont.steps
            .iter()
            .all(|s| s.rule_id != "kernel_normalize_expr")
    );

    let mixed_div = solve_ok("{mfrac({3},{1},{2})/mfrac({1},{3},{4})}", LocaleDto::En);
    assert_eq!(mixed_div.answer, "2");
    assert!(
        mixed_div
            .steps
            .iter()
            .all(|s| s.rule_id != "kernel_normalize_expr")
    );

    let neg_frac_pow = solve_ok("{(frac({8},{27}))^(-frac({2},{3}))}", LocaleDto::En);
    assert_eq!(neg_frac_pow.answer, "9/4");
    assert!(
        neg_frac_pow.steps.len() >= 3,
        "expected >= 3 steps for (8/27)^(-2/3), got {:?}",
        neg_frac_pow.steps
    );

    let trig_arith = solve_ok("{sin({2})+2+3*4}", LocaleDto::Ru);
    assert!(
        trig_arith.steps.len() >= 2,
        "expected stepwise arith inside trig sum"
    );
    assert!(
        trig_arith
            .alternative_forms
            .iter()
            .any(|f| f == "≈ 14.909297"),
        "{:?}",
        trig_arith.alternative_forms
    );
}

#[test]
fn scientific_notation_alternative_form_appears_for_very_small_and_large_values() {
    let small = solve_ok("{3.2*10^(-4)+5*10^(-5)}", LocaleDto::En);
    assert_eq!(small.answer, "37/100000");
    assert!(small.alternative_forms.iter().any(|f| f == "0.00037"));
    assert!(
        small.alternative_forms.iter().any(|f| f == "3.7 * 10^-4"),
        "expected scientific notation in {:?}",
        small.alternative_forms
    );
}
