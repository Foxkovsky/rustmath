//! Regression coverage for generalized same-base and quotient logarithmic equations
//! reducing to rational, radical, absolute-value, and higher-degree algebraic equations.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, Solution, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn solve_proved(proto: &str) -> Solution {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    let e: Expr = to_expr(&node).unwrap_or_else(|e| panic!("convert failed for {proto}: {e:?}"));
    let sol = solve(&e, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|err| panic!("solve failed for {proto}: {err:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for {proto}: {rep:?}\nsteps={:#?}\nanswer={:?}",
        sol.steps,
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: {proto}");
    sol
}

#[test]
fn quotient_and_radical_rational_log_equations_solve_and_verify() {
    for proto in [
        r"{log({5-x},{10})-frac({1},{3})*log({35-x^3},{10})=0}",
        r"{log({3-x},{10})-frac({1},{3})*log({27-x^3},{10})=0}",
        r"{frac({log({x^2},{10})},{log({6*x-5},{10})})=1}",
        r"{log({182},{2})-2*log({root2({5-x})},{2})=log({11-x},{2})+1}",
        r"{log({root2({x-9})},{5})-log({10},{5})+log({root2({2*x-1})},{5})=0}",
        r"{log({5-x},{10})+2*log({root2({3-x})},{10})=1}",
        r"{0.5*(log({x^2-55*x+90},{10})-log({x-36},{10}))=log({root2({2})},{10})}",
        r"{log({frac({x-5},{x+5})},{2})+log({x^2-25},{2})=0}",
        r"{frac({log({8},{10})-log({x-5},{10})},{log({root2({x+7})},{10})-log({2},{10})})=-1}",
        r"{2*log({x-2},{3})+log({(x-4)^2},{3})=0}",
        r"{log({root2({x-3})},{10})+log({root2({x+3})},{10})=2-0.5*log({625},{10})}",
        r"{log({8},{10})-log({root2({x+6})},{10})=log({16},{10})-log({x-2},{10})}",
        r"{2*log({root2({4-x})},{10})+log({6-x},{10})=1}",
        r"{frac({log({2*x-19},{10})-log({3*x-20},{10})},{log({x},{10})})=-1}",
        r"{log({x*(x+9)},{10})+log({frac({x+9},{x})},{10})=0}",
    ] {
        let sol = solve_proved(proto);
        assert!(
            matches!(
                sol.answer,
                Answer::RootSet { .. } | Answer::NoSolution { .. }
            ),
            "unexpected answer for {proto}: {:?}",
            sol.answer
        );
    }
}
