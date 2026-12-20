//! Coverage tests for quasi-reciprocal/shifted-biquadratic quartics, higher-root
//! rational equations, and 2-root parametric rational equations with TCB pole verification.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::canon::canon_expand;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn assert_proved_roots(proto: &str, expected: &[&str]) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for `{proto}`: {e:?}"));
    let rep = verify(&sol);
    assert!(rep.passed(), "verify failed for `{proto}`: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    let Answer::RootSet { roots, .. } = sol.answer else {
        panic!("expected RootSet for `{proto}`, got {:?}", sol.answer);
    };
    let mut got: Vec<String> = roots
        .iter()
        .map(|r| format!("{}", canon_expand(&r.expr).unwrap()))
        .collect();
    got.sort();
    let mut exp: Vec<String> = expected
        .iter()
        .map(|s| format!("{}", canon_expand(&parse_p(s)).unwrap()))
        .collect();
    exp.sort();
    assert_eq!(got, exp, "root mismatch for `{proto}`");
}

fn assert_proved_parametric(proto: &str) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for `{proto}`: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for `{proto}`: {rep:?}\nanswer={:?}",
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: `{proto}`");
    assert!(
        matches!(
            sol.answer,
            Answer::Conditional { .. } | Answer::RootSet { .. }
        ),
        "expected Conditional or RootSet for `{proto}`, got {:?}",
        sol.answer
    );
}

#[test]
fn quasi_reciprocal_shifted_biquadratic_and_radical_rational_eqs() {
    assert_proved_roots(
        r"{(2*x^2-3*x+1)*(2*x^2+5*x+1)=9*x^2}",
        &[
            "{frac({2-root2({2})},{2})}",
            "{frac({2+root2({2})},{2})}",
            "{frac({-3-root2({7})},{2})}",
            "{frac({-3+root2({7})},{2})}",
        ],
    );
    assert_proved_roots(r"{(x-1)*(x-2)*(x-3)*(x-4)=24}", &["{0}", "{5}"]);
    assert_proved_roots(
        r"{frac({1},{x^3+2})-frac({1},{x^3+3})=frac({1},{12})}",
        &["{1}", "{-root({3},{6})}"],
    );
    assert_proved_roots(
        r"{x^4-frac({50},{2*x^4-7})=14}",
        &[
            "{-2}",
            "{2}",
            "{-root({4},{frac({3},{2})})}",
            "{root({4},{frac({3},{2})})}",
        ],
    );
}

#[test]
fn parametric_rational_quadratic_equations() {
    let cases = [
        r"{frac({a*x^2},{x-1})=(a+1)^2}",
        r"{x+frac({1},{x})=2*frac({m^2+n^2},{m^2-n^2})}",
        r"{frac({x},{a+b})+frac({2*a-x},{a-b})-frac({a+b},{x})=1}",
        r"{frac({a^2-1},{a*x-1})+frac({a-x},{a})=1}",
        r"{frac({b},{x-a})+frac({a},{x-b})=2}",
        r"{frac({(x-a)^2+x*(x-a)+x^2},{(x-a)^2-x*(x-a)+x^2})=frac({19},{7})}",
        r"{frac({x-a},{x-b})+frac({x-b},{x-a})=frac({5},{2})}",
    ];
    for c in cases {
        assert_proved_parametric(c);
    }
}

#[test]
fn tamper_dropping_valid_root_on_parametric_rational_quadratic_fails() {
    let expr = parse_p(r"{frac({a*x^2},{x-1})=(a+1)^2}");
    let mut sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
    if let Answer::Conditional { ref mut branches } = sol.answer {
        for b in branches.iter_mut() {
            if let Answer::RootSet { ref mut roots, .. } = *b.answer
                && roots.len() == 2
            {
                roots.pop();
            }
        }
    }
    assert!(
        !verify(&sol).passed(),
        "forging missing valid root on parametric rational quadratic must fail"
    );
}
