//! End-to-end school number theory, percentages and nested radicals.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn canonical(input: &str) -> Expr {
    canon(&expr(input)).unwrap()
}

/// Solves, requiring a proved and independently verified result.
fn proved(input: &str) -> Answer {
    let solution = solve(&expr(input), &Opts::default()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution.answer
}

fn answer_expr(answer: &Answer) -> &Expr {
    match answer {
        Answer::Expr(expr) => expr,
        other => panic!("expected an expression answer, got {other:?}"),
    }
}

fn assert_answer(input: &str, expected: &str) {
    let answer = proved(input);
    let actual = canon(answer_expr(&answer)).unwrap();
    let expected = canonical(expected);
    assert_eq!(actual, expected, "{input} => {actual} != {expected}");
}

#[test]
fn percentages_convert_to_fractions() {
    assert_answer("{percent({50})}", "{frac({1},{2})}");
    assert_answer("{percent({25})}", "{frac({1},{4})}");
    assert_answer("{percent({200})}", "{2}");
    let eq = proved("{percent({20})*x+(-3)=-2}");
    assert!(
        matches!(eq, Answer::RootSet { ref roots, .. } if roots.len() == 1 && roots[0].expr == Expr::int(5))
    );
    let eq2 = proved("{percent({25})*x+(-4)=4}");
    assert!(
        matches!(eq2, Answer::RootSet { ref roots, .. } if roots.len() == 1 && roots[0].expr == Expr::int(32))
    );
}

#[test]
fn euclidean_gcd_is_stepwise() {
    assert_answer("{gcd({48},{18})}", "{6}");
    assert_answer("{gcd({1071},{462})}", "{21}");
    assert_answer("{gcd({0},{15})}", "{15}");
}

#[test]
fn lcm_uses_the_gcd() {
    assert_answer("{lcm({4},{6})}", "{12}");
    assert_answer("{lcm({21},{6})}", "{42}");
}

#[test]
fn number_theory_is_nary_and_zero_safe() {
    assert_answer("{gcd({0},{0})}", "{0}");
    assert_answer("{gcd({12},{18},{24})}", "{6}");
    assert_answer("{lcm({4},{6},{8})}", "{24}");
    assert_answer("{lcm({0},{5})}", "{0}");
    assert_answer("{gcd({mod({12},{5})},{lcm({2},{3})})}", "{2}");
    assert_answer("{gcd({-9223372036854775808},{6})}", "{2}");
}

#[test]
fn mod_stays_non_negative() {
    assert_answer("{mod({17},{5})}", "{2}");
    assert_answer("{mod({-7},{3})}", "{2}");
    assert_answer("{mod({20},{5})}", "{0}");
    assert_answer("{mod({7},{-1})}", "{0}");
    assert_answer("{mod({7},{-3})}", "{-2}");
}

#[test]
fn undefined_number_theory_fails_closed() {
    for input in ["{mod({5},{0})}", "{prime_factor({0})}"] {
        let err = solve(&expr(input), &Opts::default()).unwrap_err();
        assert!(
            matches!(err, math_core::ast::Unsupported::OutOfScope(_)),
            "{input} returned {err:?}"
        );
    }
}

#[test]
fn prime_factorization_is_prime_powered() {
    assert_answer("{prime_factor({72})}", "{2^3*3^2}");
    assert_answer("{prime_factor({360})}", "{2^3*3^2*5}");
    assert_answer("{prime_factor({-360})}", "{-1*2^3*3^2*5}");
    assert_answer("{prime_factor({97})}", "{97}");
}

#[test]
fn nested_radicals_denest() {
    assert_answer("{root2({3+2*root2({2})})}", "{root2({2})+1}");
    assert_answer("{root2({7-4*root2({3})})}", "{2-root2({3})}");
}

#[test]
fn conjugate_surd_products_cancel() {
    assert_answer("{(root2({2})+1)*(root2({2})-1)}", "{1}");
}

#[test]
fn binomial_surd_denominators_rationalize() {
    assert_answer("{frac({1},{root2({2})+1})}", "{root2({2})-1}");
    assert_answer("{frac({2},{root2({8})-root2({2})})}", "{root2({2})}");
}

#[test]
fn symbolic_number_theory_is_out_of_scope() {
    for input in ["{prime_factor({t^2-49})}", "{gcd({x},{6})}"] {
        let err = solve(&expr(input), &Opts::default()).unwrap_err();
        assert!(
            matches!(err, math_core::ast::Unsupported::OutOfScope(_)),
            "{input} returned {err:?}"
        );
    }
}

#[test]
fn integer_and_polynomial_gcd_have_different_domains() {
    use math_core::MethodId;
    for (source, expected) in [("{gcd({x},{6})}", "{1}"), ("{lcm({x},{6})}", "{6x}")] {
        let problem = expr(source);
        for opts in [
            Opts::default(),
            Opts::new().with_method(MethodId::ArithmeticStandard),
        ] {
            assert!(solve(&problem, &opts).is_err(), "{source}");
        }
        let polynomial = solve(&problem, &Opts::new().with_method(MethodId::PolyStandard)).unwrap();
        assert!(verify(&polynomial).passed());
        assert_eq!(polynomial.method, MethodId::PolyStandard);
        let Answer::Expr(value) = polynomial.answer else {
            panic!()
        };
        assert_eq!(canon(&value).unwrap(), canonical(expected));
    }
    assert_answer("{gcd({18},{6})}", "{6}");
}

#[test]
fn number_theory_evaluates_closed_integer_power_operands() {
    for (input, expected) in [
        ("{mod({14},{2^3})}", "{6}"),
        ("{mod({2^3},{5})}", "{3}"),
        ("{mod({2^3+1},{5})}", "{4}"),
        ("{mod({(-2)^3},{5})}", "{2}"),
        ("{mod({6/3},{2})}", "{0}"),
        ("{mod({mod({2^5},{7})},{3})}", "{1}"),
        ("{gcd({2^4},{24})}", "{8}"),
        ("{lcm({2^3},{6})}", "{24}"),
    ] {
        assert_answer(input, expected);
    }
}

#[test]
fn invalid_power_operands_cannot_produce_a_verified_remainder() {
    for input in [
        "{mod({0^0},{2})}",
        "{mod({1},{0^2})}",
        "{mod({2^(-1)},{3})}",
    ] {
        let result = solve(&expr(input), &Opts::default());
        assert!(
            !result.is_ok_and(
                |sol| matches!(sol.answer, Answer::Expr(Expr::Int(_))) && verify(&sol).passed()
            ),
            "{input}"
        );
    }
}
