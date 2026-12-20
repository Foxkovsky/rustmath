//! Coverage tests for exponential substitution, two-base factored, and log-exponent inequalities.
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

fn assert_proved_intervals(proto: &str, expected_count: usize) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for `{proto}`: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for `{proto}`: {rep:?}\nsteps={:#?}\nanswer={:?}",
        sol.steps,
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: `{proto}`");
    let Answer::IntervalSet { intervals, .. } = sol.answer else {
        panic!("expected IntervalSet for `{proto}`, got {:?}", sol.answer);
    };
    assert_eq!(
        intervals.len(),
        expected_count,
        "interval count mismatch for `{proto}`: got {intervals:?}"
    );
}

#[test]
fn exp_subst_sqrt_exponent_sk_8_049_and_149() {
    assert_proved_intervals(r"{5^(2*root2({x}))+5<5^(root2({x})+1)+5^(root2({x}))}", 1);
    assert_proved_intervals(r"{0.5^(2*root2({x}))+2>3*0.5^(root2({x}))}", 1);
}

#[test]
fn exp_subst_rational_exponent_sk_8_052() {
    assert_proved_intervals(r"{4^(frac({1},{x})-1)-2^(frac({1},{x})-2)-3<=0}", 2);
}

#[test]
fn exp_subst_reciprocal_diff_sk_8_056() {
    assert_proved_intervals(r"{frac({1},{3^x+5})<frac({1},{3^(x+1)-1})}", 1);
}

#[test]
fn exp_subst_log_exponent_sk_8_081_082_084() {
    assert_proved_intervals(r"{2^(log({x},{0.4})*log({frac({5*x},{2})},{0.4}))>1}", 2);
    assert_proved_intervals(r"{(frac({2},{5}))^(log({x^2-5*x+8},{0.25}))<=2.5}", 1);
    assert_proved_intervals(r"{5^(log({frac({x-2},{x})},{3}))<1}", 1);
}

#[test]
fn exp_subst_two_base_factored_sk_8_152_and_decreasing_base() {
    assert_proved_intervals(r"{25*2^x-10^x+5^x>25}", 1);
    assert_proved_intervals(
        r"{(frac({1},{6}))^x-4*(frac({1},{3}))^x-9*(frac({1},{2}))^x+36>0}",
        2,
    );

    let expr = parse_p(r"{4^x+2^x+1<0}");
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for empty exp ineq: {e:?}"));
    let rep = verify(&sol);
    assert!(rep.passed(), "verify failed for empty exp ineq: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert!(matches!(sol.answer, Answer::NoSolution { .. }));
}
