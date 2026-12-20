//! Regression and soundness tests for extended trigonometric equations
//! (Hermitian unit-circle exclusion, non-pi/12 denominator poles, higher powers,
//! multi-angle projective tangent, and Weierstrass half-angle reduction).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn check_batch(cases: &[(&str, &str)]) {
    let mut failures = Vec::new();
    for &(proto, var) in cases {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new().with_target_var(SymbolId::new(var))) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() || sol.confidence != Confidence::Proved {
                    failures.push(format!(
                        "{proto}: verify={rep:?} conf={:?} ans={:?}",
                        sol.confidence, sol.answer
                    ));
                }
            }
            Err(e) => failures.push(format!("{proto}: solve_err={e:?}")),
        }
    }
    assert!(
        failures.is_empty(),
        "failures ({}/{}):\n{}",
        failures.len(),
        cases.len(),
        failures.join("\n")
    );
}

#[test]
fn trig_hermitian_and_high_power_fourier_equations() {
    let cases = [
        (
            "{tan({2*x})*sin({2*x}) - 3*root2({3})*cot({2*x})*cos({2*x}) = 0}",
            "x",
        ),
        ("{tan({x}) + tan({2*x}) + tan({3*x}) = 0}", "x"),
        (
            "{sin({3*x}) + sin({x}) - sin({2*x}) = 2*cos({x})*(cos({x}) - 1)}",
            "x",
        ),
        ("{sin({2*z}) + 5*(sin({z}) + cos({z})) + 1 = 0}", "z"),
        (
            "{2*sin({2*t})^5 - sin({2*t})^3 - 6*sin({2*t})^2 + 3 = 0}",
            "t",
        ),
        (
            "{cos({x})^6 + sin({x})^6 - cos({2*x})^2 = frac({1},{16})}",
            "x",
        ),
        (
            "{2*(sin({x})^6 + cos({x})^6) - 3*(sin({x})^4 + cos({x})^4) = cos({2*x})}",
            "x",
        ),
        ("{sin({x})^6 + cos({x})^6 = frac({7},{16})}", "x"),
        ("{sin({2*x})^8 + cos({2*x})^8 = frac({41},{128})}", "x"),
        ("{tan({z})*tan({2*z}) = tan({z}) + tan({2*z})}", "z"),
        (
            "{1 - 2*cos({t})^2*(cos({2*t}) - tan({t})*sin({2*t})) = sin({t})^4 - cos({t})^4}",
            "t",
        ),
        (
            "{cos({3*x - frac({pi},{6})}) - sin({3*x - frac({pi},{6})})*tan({frac({pi},{6})}) = frac({1},{2*cos({frac({7*pi},{6})})})}",
            "x",
        ),
        (
            "{(cos({z})^(-6) - tan({z})^6 - frac({7},{3}))*(sin({z}) + cos({z}) + 2) = 0}",
            "z",
        ),
        (
            "{2*cos({2*t})^6 - cos({2*t})^4 + frac({3},{2})*sin({4*t})^2 - 3*sin({2*t})^2 = 0}",
            "t",
        ),
        (
            "{sin({2*t})*cos({2*t})*(sin({2*t})^4 + cos({2*t})^4 - 1) = frac({1},{2})*sin({4*t})^2}",
            "t",
        ),
        (
            "{sin({2*t})^3 + cos({2*t})^3 + frac({1},{2})*sin({4*t}) = 1}",
            "t",
        ),
        (
            "{4*(sin({t})*cos({t})^5 + cos({t})*sin({t})^5) + sin({2*t})^3 = 1}",
            "t",
        ),
        ("{sin({2*z}) - sin({6*z}) + 2 = 0}", "z"),
    ];
    check_batch(&cases);
}

#[test]
fn trig_rational_homogeneous_equations() {
    let cases = [
        (
            "{frac({6*cos({2*t})^3 + 2*sin({2*t})^3},{3*cos({2*t}) - sin({2*t})}) = cos({4*t})}",
            "t",
        ),
        (
            "{frac({40*(sin({frac({t},{2})})^3 - cos({frac({t},{2})})^3)},{16*sin({frac({t},{2})}) - 25*cos({frac({t},{2})})}) = sin({t})}",
            "t",
        ),
        (
            "{tan({t}) = frac({sin({t})^2 + sin({2*t}) - 1},{cos({t})^2 - sin({2*t}) + 1})}",
            "t",
        ),
        (
            "{frac({2*(cos({x})^3 + 2*sin({x})^3)},{2*sin({x}) + 3*cos({x})}) = sin({2*x})}",
            "x",
        ),
        (
            "{frac({sin({x})^3 + cos({x})^3},{2*cos({x}) - sin({x})}) = cos({2*x})}",
            "x",
        ),
        (
            "{frac({cos({z})^2*(1 + cot({z})) - 3},{sin({z}) - cos({z})}) = 3*cos({z})}",
            "z",
        ),
        (
            "{2*tan({x}) + tan({2*x}) + 2*tan({x})*tan({3*x}) + tan({2*x})*tan({3*x}) = 0}",
            "x",
        ),
        (
            "{frac({4*cos({t})^2 - 1},{sin({t})}) = cot({t})*(1 + 2*cos({2*t}))}",
            "t",
        ),
        (
            "{frac({1 + sin({2*x})},{1 - sin({2*x})}) + 2*frac({1 + tan({x})},{1 - tan({x})}) - 3 = 0}",
            "x",
        ),
        ("{37*tan({3*x}) = 11*tan({x})}", "x"),
        (
            "{frac({1 - sin({z})^6 - cos({z})^6},{1 - sin({z})^4 - cos({z})^4}) = 2*cos({3*z})^2}",
            "z",
        ),
    ];
    check_batch(&cases);
}

#[test]
fn trig_weierstrass_and_neg_pow_equations() {
    let cases = [
        (
            "{frac({1},{cos({2*t})}) + frac({1},{sin({2*t})}) + frac({1},{cos({2*t})*sin({2*t})}) - 5 = 0}",
            "t",
        ),
        (
            "{sin({2*x}) - 2*cos({x})^2 + 4*(sin({x}) - cos({x}) + tan({x}) - 1) = 0}",
            "x",
        ),
        ("{cot({x})*(1 - frac({1},{2})*cos({2*x})) = 1}", "x"),
        (
            "{5*(1 - sin({2*x})) - 16*(sin({x}) - cos({x})) + 3 = 0}",
            "x",
        ),
        (
            "{frac({4*sin({z})^4},{(1 + cos({2*z}))^2}) - 2*cos({z})^(-2) - 1 = 0}",
            "z",
        ),
        (
            "{frac({8*sin({2*x})^(-2) + 1},{cos({x})^(-2) + tan({x})^2}) = cot({x})^2 + frac({4},{3})}",
            "x",
        ),
        (
            "{2*cos({frac({x},{2})})^2*(1 - sin({x})) + cos({x})^2 = 0}",
            "x",
        ),
        (
            "{cot({2*x})^2 + frac({3*(cos({3*x}) - cos({x}))},{sin({3*x}) - sin({x})}) + 2 = 0}",
            "x",
        ),
        (
            "{frac({4*sin({frac({t},{2})})^2 - 1},{cos({t})}) = tan({t})*(1 - 2*cos({t}))}",
            "t",
        ),
        (
            "{sin({x})^3*(1 - cot({x})) + cos({x})^3*(1 - tan({x})) = frac({3},{2})*cos({2*x})}",
            "x",
        ),
        (
            "{frac({sin({x})^2 - tan({x})^2},{cos({x})^2 - cot({x})^2}) - tan({x})^6 + tan({x})^4 - tan({x})^2 = 0}",
            "x",
        ),
    ];
    check_batch(&cases);
}

#[test]
fn rejects_tampered_trig_families_and_pole_injection() {
    // 1. Dropping a solution family from a rational-tangent equation must fail verify.
    let eq = parse_p("{frac({sin({x})^3 + cos({x})^3},{2*cos({x}) - sin({x})}) = cos({2*x})}");
    let mut sol = solve(&eq, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol).passed());
    if let Answer::PeriodicSet {
        ref mut families, ..
    } = sol.answer
    {
        assert!(families.len() >= 2);
        families.pop();
    }
    assert!(
        !verify(&sol).passed(),
        "dropping a periodic family must fail TCB trig verification"
    );

    // 2. Dropping a family from a Hermitian-certified Fourier equation must fail verify.
    let eq2 = parse_p("{tan({x}) + tan({2*x}) + tan({3*x}) = 0}");
    let mut sol2 = solve(&eq2, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol2).passed());
    if let Answer::PeriodicSet {
        ref mut families, ..
    } = sol2.answer
    {
        families.pop();
    }
    assert!(
        !verify(&sol2).passed(),
        "dropping a Fourier family must fail TCB harmonic verification"
    );

    // 3. Injecting an excluded denominator pole (tan x = -1 on tan(2x)) must fail verify.
    let eq3 =
        parse_p("{2*tan({x}) + tan({2*x}) + 2*tan({x})*tan({3*x}) + tan({2*x})*tan({3*x}) = 0}");
    let mut sol3 = solve(&eq3, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    assert!(verify(&sol3).passed());
    if let Answer::PeriodicSet {
        ref mut families, ..
    } = sol3.answer
    {
        let mut bad = families[0].clone();
        bad.base = parse_p("{-frac({pi},{4})}");
        families.push(bad);
    }
    assert!(
        !verify(&sol3).passed(),
        "injecting an excluded pole family must fail TCB trig verification"
    );
}
