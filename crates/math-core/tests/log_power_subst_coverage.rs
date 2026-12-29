//! Regression coverage for power-log equations (`x^{P(log_B(x))} = c*x^r`)
//! and variable-base / polynomial logarithmic substitutions (`t = log_B(x)`).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Completeness, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::canon::surd::QuadSurd;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for {proto}: {e:?}"))
}

fn assert_proved_roots(proto: &str, expected: &[&str], require_complete: bool) {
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
    let (roots, completeness) = match &sol.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => (
            roots.iter().map(|r| r.expr.clone()).collect::<Vec<_>>(),
            *completeness,
        ),
        other => match other.as_finite_real_roots() {
            Some(rs) => (rs, Completeness::Complete),
            None => panic!("expected RootSet for {proto}, got {:?}", sol.answer),
        },
    };
    if require_complete {
        assert_eq!(
            completeness,
            Completeness::Complete,
            "expected Complete for {proto}"
        );
    }
    assert_eq!(
        roots.len(),
        expected.len(),
        "root count mismatch for {proto}: got {roots:?}"
    );
    for exp_str in expected {
        let exp_surd = QuadSurd::try_from_expr(&parse_p(exp_str))
            .expect("expected surd")
            .expect("some surd");
        assert!(
            roots
                .iter()
                .any(|r| { QuadSurd::try_from_expr(r).ok().flatten().as_ref() == Some(&exp_surd) }),
            "missing expected root {exp_str} in {roots:?} for {proto}"
        );
    }
}

#[test]
fn power_log_equations_coverage() {
    assert_proved_roots(
        r"{x^frac({log({x},{10})+5},{3})=10^(5+log({x},{10}))}",
        &[r"{frac({1},{100000})}", r"{1000}"],
        true,
    );
    assert_proved_roots(
        r"{x^((log({x},{10}))^2-2*log({x},{10}))=1}",
        &[r"{1}", r"{100}"],
        true,
    );
    assert_proved_roots(
        r"{x^(log({x},{4})-2)=2^(3*(log({x},{4})-1))}",
        &[r"{2}", r"{64}"],
        true,
    );
    assert_proved_roots(
        r"{root2({x^log({root2({x})},{10})})=10}",
        &[r"{frac({1},{100})}", r"{100}"],
        true,
    );
    assert_proved_roots(
        r"{x^log({x},{10})=1000*x^2}",
        &[r"{frac({1},{10})}", r"{1000}"],
        true,
    );
    assert_proved_roots(
        r"{27*x^log({x},{27})=x^frac({10},{3})}",
        &[r"{3}", r"{19683}"],
        true,
    );
}

#[test]
fn variable_base_and_poly_log_coverage() {
    assert_proved_roots(
        r"{(log({x^2},{10}))^2=1}",
        &[
            r"{-root2({10})}",
            r"{-frac({root2({10})},{10})}",
            r"{frac({root2({10})},{10})}",
            r"{root2({10})}",
        ],
        true,
    );
    assert_proved_roots(
        r"{(log({10*x},{10}))^2+log({x},{10})=19}",
        &[r"{frac({1},{1000000})}", r"{1000}"],
        true,
    );
    assert_proved_roots(
        r"{log({9*x^2},{x})*(log({x},{3}))^2=4}",
        &[r"{frac({1},{9})}", r"{3}"],
        true,
    );
    assert_proved_roots(
        r"{log({9},{x})+log({729},{x^2})=10}",
        &[r"{root2({3})}"],
        true,
    );
    assert_proved_roots(
        r"{log({x},{2})+log({x},{4})+log({x},{8})=11}",
        &[r"{64}"],
        false,
    );
    assert_proved_roots(
        r"{2*log({27},{x})-3*log({x},{27})=1}",
        &[r"{frac({1},{27})}", r"{9}"],
        true,
    );
    assert_proved_roots(
        r"{log({x},{3})*log({x},{9})*log({x},{27})*log({x},{81})=frac({2},{3})}",
        &[r"{frac({1},{9})}", r"{9}"],
        true,
    );
    assert_proved_roots(
        r"{log({2},{x})+log({x},{2})=frac({5},{2})}",
        &[r"{root2({2})}", r"{4}"],
        true,
    );
}

#[test]
fn log_power_reduction_keeps_both_real_branches_when_the_equation_is_symmetric() {
    for input in [
        "{x^2=2^log({x^2},{4})}",
        "{x*x=2^log({x^2},{4})}",
        "{x^3=x*2^log({x^2},{4})}",
        "{root2({x^2})=2^log({x^2},{16})}",
    ] {
        assert_proved_roots(input, &["{-1}", "{1}"], true);
    }
    for input in [
        "{(x^2)^log({x^2},{2})=16}",
        "{(log({root2({x^2})},{2}))^2=1}",
    ] {
        assert_proved_roots(input, &["{-2}", "{-1/2}", "{1/2}", "{2}"], true);
    }
}

#[test]
fn log_power_reduction_does_not_mirror_one_sided_domains_or_opposite_signs() {
    for input in ["{x^2=2^log({x},{4})}", "{x=2^log({x^2},{16})}"] {
        assert_proved_roots(input, &["{1}"], true);
    }
}
