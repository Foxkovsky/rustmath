//! Regression tests for special-function antiderivatives/derivatives (`Confidence::Proved`)
//! and closed numeric definite quadrature (`Confidence::Numeric`).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

const PROVED_CASES: &[(&str, &str)] = &[
    ("int_gauss_1", r"{integral({\e^(-x^2)},{x})}"),
    ("int_gauss_half", r"{integral({\e^(-frac({x^2},{2}))},{x})}"),
    ("int_gauss_shift", r"{integral({\e^(-(2*x-1)^2)},{x})}"),
    ("int_si", "{integral({frac({sin({x})},{x})},{x})}"),
    ("int_si_scaled", "{integral({frac({sin({3*x})},{x})},{x})}"),
    ("int_ci", "{integral({frac({cos({x})},{x})},{x})}"),
    ("int_ei", r"{integral({frac({\e^x},{x})},{x})}"),
    ("int_li", "{integral({frac({1},{ln({x})})},{x})}"),
    ("int_li_pow", "{integral({frac({x^2},{ln({x})})},{x})}"),
    ("int_fresnel_s", "{integral({sin({x^2})},{x})}"),
    ("int_fresnel_c", "{integral({cos({x^2})},{x})}"),
    ("def_gauss", r"{integral_def({0},{1},{\e^(-x^2)},{x})}"),
    (
        "def_si",
        r"{integral_def({0},{\pi},{frac({sin({x})},{x})},{x})}",
    ),
    ("def_fresnel_c", "{integral_def({0},{1},{cos({x^2})},{x})}"),
    ("deriv_erf", "{derivation_diff({x},{erf({x})})}"),
    ("deriv_si", "{derivation_diff({x},{Si({x})})}"),
    ("deriv_ci", "{derivation_diff({x},{Ci({x})})}"),
    ("deriv_ei", "{derivation_diff({x},{Ei({x})})}"),
    ("deriv_li", "{derivation_diff({x},{li({x})})}"),
    ("deriv_fs", "{derivation_diff({x},{fresnels({x})})}"),
    ("deriv_fc", "{derivation_diff({x},{fresnelc({x})})}"),
];

#[test]
fn special_function_integrals_and_derivatives_prove() {
    let mut fails = Vec::new();
    for &(id, proto) in PROVED_CASES {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    fails.push(format!("{id}: VERIFY failed {rep:?}"));
                } else if sol.confidence != Confidence::Proved {
                    fails.push(format!("{id}: expected Proved, got {:?}", sol.confidence));
                }
            }
            Err(e) => fails.push(format!("{id}: SOLVE failed {e:?}")),
        }
    }
    assert!(
        fails.is_empty(),
        "Special-func failures:\n{}",
        fails.join("\n")
    );
}

const NUMERIC_CASES: &[(&str, &str, f64)] = &[
    (
        "dem_6_368",
        "{integral_def({-1},{1},{root({3},{8+x^3})},{x})}",
        3.999_004_83,
    ),
    (
        "dem_6_369",
        r"{integral_def({0},{2*\pi},{frac({1},{root2({5+2*sin({x})})})},{x})}",
        2.902_524_74,
    ),
    (
        "dem_6_370",
        "{integral_def({0},{1},{root2({(1+x)*(1+x^3)})},{x})}",
        1.367_969_41,
    ),
    (
        "dem_6_371",
        "{integral_def({0},{1},{root2({(4+x^3)*x})},{x})}",
        1.386_971_76,
    ),
];

#[test]
fn closed_non_elementary_definite_integrals_certify_numeric() {
    let mut fails = Vec::new();
    for &(id, proto, expected) in NUMERIC_CASES {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(mut sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    fails.push(format!("{id}: VERIFY failed {rep:?}"));
                    continue;
                }
                if sol.confidence != Confidence::Numeric {
                    fails.push(format!("{id}: expected Numeric, got {:?}", sol.confidence));
                    continue;
                }
                if let Answer::Expr(ref val) = sol.answer {
                    let approx: f64 = match val {
                        Expr::Rat(r) => {
                            let n: f64 = r.numer().to_string().parse().unwrap();
                            let d: f64 = r.denom().to_string().parse().unwrap();
                            n / d
                        }
                        Expr::Int(i) => i.to_string().parse().unwrap(),
                        other => panic!("{id}: unexpected numeric answer {other:?}"),
                    };
                    if (approx - expected).abs() > 1e-6 {
                        fails.push(format!("{id}: got {approx}, expected ~{expected}"));
                    }
                    // Mutation check: forged value must be rejected.
                    let wrong = Expr::add(vec![val.clone(), Expr::rat(1, 10)]);
                    if let Some(last) = sol.steps.last_mut() {
                        last.after = wrong.clone();
                    }
                    sol.answer = Answer::Expr(wrong);
                    if verify(&sol).passed() {
                        fails.push(format!("{id}: forged numeric answer accepted!"));
                    }
                } else {
                    fails.push(format!("{id}: expected Answer::Expr, got {:?}", sol.answer));
                }
            }
            Err(e) => fails.push(format!("{id}: SOLVE failed {e:?}")),
        }
    }
    assert!(
        fails.is_empty(),
        "Numeric definite failures:\n{}",
        fails.join("\n")
    );
}

#[test]
fn truly_non_elementary_indefinite_and_complex_domain_still_rejected() {
    assert!(solve(&parse_p(r"{integral({\e^(x^2)},{x})}"), &Opts::new()).is_err());
    assert!(solve(&parse_p(r"{integral({\e^(x^3)},{x})}"), &Opts::new()).is_err());
    assert!(
        solve(
            &parse_p("{integral_def({0},{1},{frac({1},{root2({x-1})})},{x})}"),
            &Opts::new()
        )
        .is_err()
    );
}
