//! Tests for symbolic shifted-factorial rational simplification and independent TCB verification.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, to_expr};
use math_core::parser::parse_protocol;
use math_core::verify::verify;
use math_core::{Opts, solve_with_report};

fn solve_expr(protocol: &str) -> (math_core::ast::Solution, math_core::ast::Report, Expr) {
    let parsed = parse_protocol(protocol).unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::new()).unwrap();
    assert!(report.passed(), "{protocol}: {report:?}");
    assert_eq!(solution.confidence, Confidence::Proved);
    let Answer::Expr(ans) = solution.answer.clone() else {
        panic!(
            "expected Expr answer for {protocol}, got {:?}",
            solution.answer
        );
    };
    (solution, report, ans)
}

fn parse_expr(protocol: &str) -> Expr {
    let parsed = parse_protocol(protocol).unwrap();
    to_expr(&parsed).unwrap()
}

#[test]
fn simplifies_and_verifies_shifted_factorial_rational_expressions() {
    let cases = [
        (
            "{frac({factorial({n})},{factorial({n+1})-factorial({n})})}",
            "{frac({1},{n})}",
        ),
        (
            "{frac({factorial({n+2})+factorial({n+1})},{factorial({n+2})-factorial({n+1})})}",
            "{frac({n+3},{n+1})}",
        ),
        (
            "{frac({(n+2)*factorial({n})},{factorial({n+1})})}",
            "{frac({n+2},{n+1})}",
        ),
        (
            "{frac({(factorial({n+2})+factorial({n}))*(n+1)},{factorial({n+2})*(n^2+3*n+3)})}",
            "{frac({1},{n+2})}",
        ),
        ("{frac({factorial({n+1})},{factorial({n-1})})}", "{n^2+n}"),
        (
            "{frac({factorial({n+2})},{factorial({n})})-(n+1)^2}",
            "{n+1}",
        ),
    ];
    for (input, expected_str) in cases {
        let (sol, _rep, ans) = solve_expr(input);
        let expected = math_core::canon::canon(&parse_expr(expected_str)).unwrap();
        assert_eq!(
            ans, expected,
            "mismatch for {input}: got {ans} vs {expected}"
        );
        assert!(
            sol.steps.len() >= 2,
            "expected multi-step factorial expansion for {input}, got {:?}",
            sol.steps
        );
    }
}

#[test]
fn adversarial_forged_symbolic_factorial_simplification_is_rejected() {
    let (mut sol, _rep, _ans) =
        solve_expr("{frac({factorial({n})},{factorial({n+1})-factorial({n})})}");
    // Forge wrong final answer: 1/(n+1) instead of 1/n.
    let forged = math_core::canon::canon(&parse_expr("{frac({1},{n+1})}")).unwrap();
    sol.steps.last_mut().unwrap().after = forged.clone();
    sol.answer = Answer::Expr(forged);
    let report = verify(&sol);
    assert!(
        !report.passed(),
        "forged symbolic factorial answer must be rejected: {report:?}"
    );
}
