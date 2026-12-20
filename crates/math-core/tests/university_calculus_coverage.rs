#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! Integration tests for university calculus coverage (Batch 4):
//! exact non-polynomial areas, higher-order & positive-bound Leibniz rules,
//! and elementary indefinite/improper integrals.

use math_core::ast::{Answer, Confidence, Expr, Opts, Solution};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn parse_expr(input: &str) -> Expr {
    let core =
        parse_protocol(input).unwrap_or_else(|err| panic!("parse failed for {input}: {err}"));
    to_expr(&core).unwrap_or_else(|err| panic!("lower failed for {input}: {err}"))
}

fn solve_proved(input: &str, opts: &Opts) -> Solution {
    let problem = parse_expr(input);
    let sol =
        solve(&problem, opts).unwrap_or_else(|err| panic!("solve failed for {input}: {err:?}"));
    let report = verify(&sol);
    assert!(
        report.passed(),
        "verification failed for {input}: {report:?}"
    );
    assert_eq!(
        sol.confidence,
        Confidence::Proved,
        "expected Proved for {input}, got {:?}",
        sol.confidence
    );
    assert!(
        sol.steps.len() >= 2 || sol.steps.iter().any(|s| s.detail.is_some()),
        "expected non-black-box walkthrough for {input}"
    );
    sol
}

fn assert_expr_answer(sol: &Solution, expected: &str) {
    let Answer::Expr(actual) = &sol.answer else {
        panic!("expected Expr answer, got {:?}", sol.answer);
    };
    let expected = canon(&parse_expr(expected)).expect("canonicalize expected");
    assert_eq!(actual, &expected, "answer mismatch");
}

#[test]
fn nonpoly_exact_areas_are_proved() {
    let area = Opts::new().with_area_mode(true);
    let s1 = solve_proved(
        r"{integral_def({0},{4},{2*root2({x})-frac({x^2},{4})},{x})}",
        &area,
    );
    assert_expr_answer(&s1, r"{frac({16},{3})}");

    let s2 = solve_proved(r"{integral_def({1},{2},{\e^(-x)},{x})}", &area);
    assert_expr_answer(&s2, r"{frac({1},{\e})-frac({1},{\e^2})}");

    let s3 = solve_proved(r"{integral_def({2},{3},{frac({2},{x})},{x})}", &area);
    assert!(matches!(s3.answer, Answer::Expr(_)));

    let s4 = solve_proved(r"{integral_def({1},{3},{4-x-frac({3},{x})},{x})}", &area);
    assert!(matches!(s4.answer, Answer::Expr(_)));

    // Rational integrand with interior zero x = 2 on [1, 3].
    let s5 = solve_proved(r"{integral_def({1},{3},{frac({2},{x})-1},{x})}", &area);
    assert!(matches!(s5.answer, Answer::Expr(_)));
}

#[test]
fn leibniz_positive_bounds_and_higher_order_are_proved() {
    let opts = Opts::new();
    // sch_20_51: d/dx int_1^{3x^2} sqrt(t^5 + 1) dt = 6x * sqrt((3x^2)^5 + 1).
    let s1 = solve_proved(
        r"{derivation_diff({x},{integral_def({1},{3x^2},{root2({t^5+1})},{t})})}",
        &opts,
    );
    assert!(matches!(s1.answer, Answer::Expr(_)));

    // sch_20_73: d^2/dx^2 int_{1988}^x cos(2t) dt = -2 sin(2x).
    let s2 = solve_proved(
        r"{nderivation_diff({x},{2},{integral_def({1988},{x},{cos({2t})},{t})})}",
        &opts,
    );
    assert_expr_answer(&s2, r"{-2*sin({2*x})}");
}

#[test]
fn elementary_indefinite_integrals_batch4_are_proved() {
    let opts = Opts::new();
    for proto in [
        r"{integral({5 root({3},{x^2})},{x})}",
        r"{integral({frac({1},{root({3},{5^x})})},{x})}",
        r"{integral({2^x \e^x},{x})}",
        r"{integral({2^x*(1+3x^2*2^(-x))},{x})}",
        r"{integral({frac({2-sin({x})},{(sin({x}))^2})},{x})}",
        r"{integral({frac({(cos({x}))^2+3 cos({x})-2},{cos({x})})},{x})}",
        r"{integral({(coth({x}))^2},{x})}",
        r"{integral({frac({x^3},{x^8+1})},{x})}",
        r"{integral({frac({x},{root2({x^4+1})})},{x})}",
        r"{integral({(2-x^3)^2 x},{x})}",
    ] {
        let sol = solve_proved(proto, &opts);
        assert!(
            matches!(sol.answer, Answer::Antiderivative { .. }),
            "expected antiderivative for {proto}, got {:?}",
            sol.answer
        );
    }
}

#[test]
fn improper_integrals_batch4_are_proved() {
    let opts = Opts::new();
    let s1 = solve_proved(
        r"{integral_def({2},{+\infty},{frac({x},{root2({(x^2+5)^3})})},{x})}",
        &opts,
    );
    assert_expr_answer(&s1, r"{frac({1},{3})}");

    let s2 = solve_proved(r"{integral_def({0},{+\infty},{x \e^(-x^2)},{x})}", &opts);
    assert_expr_answer(&s2, r"{frac({1},{2})}");
}
