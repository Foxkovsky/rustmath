//! Regression coverage for reducible-base logarithmic sum, quotient, product,
//! and squared/abs single-log inequalities.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for {proto}: {e:?}"))
}

fn assert_proved_intervals(proto: &str, expected_count: usize) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for {proto}: {rep:?}\nsteps={:#?}\nanswer={:?}",
        sol.steps,
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: {proto}");
    let Answer::IntervalSet { intervals, .. } = sol.answer else {
        panic!("expected IntervalSet for {proto}, got {:?}", sol.answer);
    };
    assert_eq!(
        intervals.len(),
        expected_count,
        "interval count mismatch for {proto}: got {intervals:?}"
    );
}

#[test]
fn reducible_base_log_sum_inequalities() {
    assert_proved_intervals(r"{2*log({x-2},{8})-log({x-3},{8})>frac({2},{3})}", 2);
    assert_proved_intervals(r"{log({x-2},{1.2})+log({x+2},{1.2})<log({5},{1.2})}", 1);
    assert_proved_intervals(
        r"{frac({1},{2})+log({x},{9})-log({5*x},{3})>log({x+3},{frac({1},{3})})}",
        1,
    );
    assert_proved_intervals(
        r"{log({x},{3})+log({x},{root2({3})})+log({x},{frac({1},{3})})<6}",
        1,
    );
    assert_proved_intervals(r"{log({x+7},{4})>log({x+1},{2})}", 1);
    assert_proved_intervals(r"{log({x+3},{0.5})<log({x+15},{0.25})}", 1);
    assert_proved_intervals(
        r"{log({x-1},{frac({1},{3})})+log({x+1},{frac({1},{3})})+log({5-x},{root2({3})})<1}",
        1,
    );
    // Negative-denominator rational arguments and sqrt log-sum in system.
    assert_proved_intervals(r"{log({frac({3*x-5},{x+1})},{3})<=1}", 1);
    assert_proved_intervals(r"{log({frac({3*x-1},{x+2})},{frac({1},{3})})<1}", 2);
    assert_proved_intervals(r"{log({frac({2*x-8},{x-2})},{1.5})<0}", 1);
    assert_proved_intervals(
        r"{log({root2({x+7})},{10})>log({x-5},{10})-2*log({2},{10})}",
        1,
    );
}

#[test]
fn log_quotient_product_and_abs_sq_inequalities() {
    assert_proved_intervals(r"{(log({x-1},{0.2}))^2>4}", 2);
    assert_proved_intervals(r"{abs({3-log({x},{2})})<2}", 1);
    assert_proved_intervals(r"{frac({3*x^2-16*x+21},{log({x^2+4},{0.3})})<0}", 2);
    assert_proved_intervals(r"{frac({log({x^2+3},{5})},{4*x^2-16*x})<0}", 1);
    assert_proved_intervals(
        r"{frac({log({7},{10})-log({-8*x-x^2},{10})},{log({x+3},{10})})>0}",
        2,
    );
    assert_proved_intervals(
        r"{frac({1},{log({x-1},{2})})<frac({1},{log({root2({x+1})},{2})})}",
        2,
    );
}
