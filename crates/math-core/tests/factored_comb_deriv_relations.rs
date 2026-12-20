//! Regression coverage for high-degree factored inequalities, single-variable
//! combinatorial equations, and embedded-derivative relations.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, Solution, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn expr(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for {proto}: {e:?}"))
}

fn solve_proved(proto: &str, var: Option<&str>) -> Solution {
    let e = expr(proto);
    let opts = match var {
        Some(v) => Opts::new().with_target_var(SymbolId::new(v)),
        None => Opts::new(),
    };
    let sol = solve(&e, &opts).unwrap_or_else(|err| panic!("solve failed for {proto}: {err:?}"));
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
fn high_degree_factored_polynomial_and_rational_inequalities_solve_and_verify() {
    for proto in [
        r"{(x-3)^4*(x+1)^3*x^2<0}",
        r"{(x-3)^4*(x+1)^3*x^2<=0}",
        r"{(x-3)^4*(x+1)^3*x^2>0}",
        r"{(x-3)^4*(x+1)^3*x^2>=0}",
        r"{(x+3)*(x-2)^2*(x+1)^3*(x-4)^4>0}",
        r"{(x+3)*(x-2)^2*(x+1)^3*(x-4)^4<0}",
        r"{frac({(x-1)^5},{(x+2)^4*(x-3)^3})>=0}",
    ] {
        let sol = solve_proved(proto, Some("x"));
        assert!(
            matches!(sol.answer, Answer::IntervalSet { .. }),
            "expected IntervalSet for {proto}, got {:?}",
            sol.answer
        );
    }
    let empty = solve_proved(r"{(x-1)^4*(x+2)^6<0}", Some("x"));
    assert!(
        matches!(empty.answer, Answer::NoSolution { .. }),
        "expected NoSolution, got {:?}",
        empty.answer
    );
}

#[test]
fn single_variable_combinatorial_equations_solve_and_verify() {
    for (proto, expected_roots) in [
        (
            r"{frac({factorial({x})},{factorial({x-2})})*choose({x},{x-1})=48}",
            vec![4],
        ),
        (
            r"{choose({x},{1})+6*choose({x},{2})+6*choose({x},{3})=9*x^2-14*x}",
            vec![7],
        ),
        (
            r"{frac({factorial({x})},{factorial({x-3})})+choose({x},{x-2})=14*x}",
            vec![5],
        ),
        (
            r"{frac({factorial({x})},{factorial({x-3})})-2*choose({x},{4})=3*frac({factorial({x})},{factorial({x-2})})}",
            vec![6, 11],
        ),
        (
            r"{frac({factorial({x})},{factorial({x-5})*choose({x-2},{x-5})})=336}",
            vec![8],
        ),
        (
            r"{frac({factorial({x})},{factorial({3})})=x*factorial({x-2})}",
            vec![7],
        ),
        (
            r"{frac({factorial({x+1})},{factorial({2})})+2*factorial({x-1})=frac({30},{7})*factorial({x})}",
            vec![7],
        ),
        (
            r"{frac({factorial({x+3})},{frac({factorial({x})},{factorial({x-5})})*factorial({x-5})})=720}",
            vec![7],
        ),
    ] {
        let sol = solve_proved(proto, Some("x"));
        let Answer::RootSet { roots, .. } = &sol.answer else {
            panic!("expected RootSet for {proto}, got {:?}", sol.answer);
        };
        let got: Vec<i64> = roots
            .iter()
            .map(|r| match &r.expr {
                Expr::Int(v) => v.to_i64().expect("i64 root"),
                other => panic!("non-integer root {other:?} for {proto}"),
            })
            .collect();
        assert_eq!(got, expected_roots, "root mismatch for {proto}");
    }
    for proto in [
        r"{choose({x+1},{x-2})+2*choose({x-1},{x-1})=7*(x-1)}",
        r"{frac({frac({factorial({x+1})},{factorial({x-3})})},{frac({factorial({x+1})},{factorial({x-2})})-choose({x},{x-4})})=frac({24},{23})}",
    ] {
        let no_sol = solve_proved(proto, Some("x"));
        assert!(
            matches!(no_sol.answer, Answer::NoSolution { .. }),
            "expected NoSolution for {proto}, got {:?}",
            no_sol.answer
        );
    }
}

#[test]
fn embedded_derivative_equations_and_inequalities_solve_and_verify() {
    for proto in [
        r"{derivation_diff({x},{frac({x^3+1},{x})})<derivation_diff({x},{5*x+frac({1},{x})})}",
        r"{derivation_diff({x},{2*x^3+12*x^2})+derivation_diff({x},{9*x^2+72*x})<=0}",
        r"{1+5*frac({1},{1-x})+6*derivation_diff({x},{frac({1},{1-x})})=0}",
    ] {
        let sol = solve_proved(proto, Some("x"));
        assert!(
            matches!(
                sol.answer,
                Answer::RootSet { .. } | Answer::IntervalSet { .. }
            ),
            "unexpected answer for {proto}: {:?}",
            sol.answer
        );
    }
}
