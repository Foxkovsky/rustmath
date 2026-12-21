//! Regression tests for extended area isolation, nonnegative improper areas,
//! and Taylor/Maclaurin expansions of definite integrals.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Confidence, Expr, Opts, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn solve_proved(proto: &str) -> math_core::ast::Solution {
    let expr = parse_p(proto);
    let sol =
        solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve failed `{proto}`: {e:?}"));
    let rep = verify(&sol);
    assert!(rep.passed(), "verify failed `{proto}`: {rep:?}");
    assert_eq!(
        sol.confidence,
        Confidence::Proved,
        "expected Proved for `{proto}`"
    );
    sol
}

#[test]
fn extended_area_integrals_verify() {
    let cases = [
        r"{integral_def({\e},{\e^2},{ln({x})},{x})}",
        r"{integral_def({1},{\e},{ln({x})},{x})}",
        r"{integral_def({1},{\e},{frac({ln({x})},{x})},{x})}",
        r"{integral_def({0},{frac({\pi},{2})},{(sin({x}))^2*cos({x})},{x})}",
        r"{integral_def({0},{1},{y^(frac({1},{3}))+y},{y})}",
        r"{integral_def({0},{frac({\pi},{4})},{cos({x})-sin({x})},{x})}",
        r"{integral_def({0},{1},{root2({x})-x^3},{x})}",
        r"{integral_def({0},{2},{abs({(x-1)^3})},{x})}",
        r"{integral_def({0},{frac({1},{2})},{frac({1},{root2({1-x^2})})},{x})}",
        r"{integral_def({root2({2})},{2},{frac({1},{x*root2({x^2-1})})},{x})}",
        r"{integral_def({0},{1},{frac({x},{root2({1-x^2})})},{x})}",
        r"{integral_def({0},{inf},{\e^(-2x)},{x})}",
        r"{integral_def({1},{inf},{frac({1},{x})-frac({1},{x+1})},{x})}",
        r"{integral_def({0},{inf},{frac({1},{x^2+6x+10})},{x})}",
    ];
    let mut fails = Vec::new();
    for proto in cases {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new().with_area_mode(true)) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    fails.push(format!("VERIFY `{proto}`: {rep:?}"));
                }
            }
            Err(e) => fails.push(format!(
                "SOLVE `{proto}` (canon={:?}): {e:?}",
                math_core::canon::canon(&expr)
            )),
        }
    }
    assert!(fails.is_empty(), "Area failures:\n{}", fails.join("\n"));
}

#[test]
fn taylor_of_integrals_proved() {
    let cases = [
        r"{taylor({integral_def({0},{z},{\e^(-frac({t^2},{2}))},{t})},{z},{0},{5})}",
        r"{taylor({integral_def({0},{z},{frac({sin({t^2})},{t})},{t})},{z},{0},{5})}",
        r"{taylor({integral_def({0},{x},{frac({ln({1+t^2})},{t})},{t})},{x},{0},{5})}",
        r"{taylor({frac({1},{2*root2({x})})*integral_def({0},{x},{frac({sin({t})},{root2({t})})},{t})},{x},{0},{5})}",
        r"{taylor({integral_def({0},{x},{cos({t^2})},{t})},{x},{0},{5})}",
        r"{taylor({integral_def({0},{x},{frac({1},{root2({1+t^3})})},{t})},{x},{0},{5})}",
        r"{taylor({integral_def({0},{x},{frac({sin({t})},{t})},{t})},{x},{0},{5})}",
    ];
    for proto in cases {
        let _ = solve_proved(proto);
    }
}
