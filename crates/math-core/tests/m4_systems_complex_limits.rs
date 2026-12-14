//! End-to-end coverage for higher-order linear systems, complex powers, and limits.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, DivergenceKind, Expr, MethodId, Obligation, Opts, Solution, SymbolId,
    Unsupported,
};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn answer_expr(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}

fn solve_answer(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::new())
        .unwrap_or_else(|err| panic!("{input} failed: {err:?}"));
    assert!(verify(&solution).passed(), "{input}");
    solution
}

#[test]
fn four_by_four_unique_system_solves_with_steps() {
    let input = "{system({=({2*x_1-x_2+3*x_3+2*x_4},{4})},\
        {=({3*x_1+3*x_2+3*x_3+2*x_4},{6})},\
        {=({3*x_1-x_2-x_3+2*x_4},{6})},\
        {=({3*x_1-x_2+3*x_3-x_4},{6})})}";
    let solution = solve_ok(input);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    assert!(solution.steps.len() >= 2);
    let Answer::SystemSolution { assignments, .. } = &solution.answer else {
        panic!("expected system solution");
    };
    for (name, value) in [("x_1", 2), ("x_2", 0), ("x_3", 0), ("x_4", 0)] {
        assert_eq!(
            assignments.get(&SymbolId::new(name)),
            Some(&Expr::int(value))
        );
    }
}

#[test]
fn four_by_four_underdetermined_system_reports_free_variables() {
    let input = "{system({=({x_1+x_2+x_3+x_4},{4})},\
        {=({2*x_1+2*x_2+2*x_3+2*x_4},{8})},\
        {=({x_1-x_2},{0})},\
        {=({2*x_1-2*x_2},{0})})}";
    let solution = solve_ok(input);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    let Answer::SystemSolution { free_vars, .. } = &solution.answer else {
        panic!("expected system solution");
    };
    assert!(!free_vars.is_empty());
}

#[test]
fn five_by_five_triangular_system_solves_and_six_by_six_is_rejected() {
    let input = "{system({=({x_1},{1})},{=({x_1+x_2},{3})},\
        {=({x_2+x_3},{5})},{=({x_3+x_4},{7})},{=({x_4+x_5},{9})})}";
    let solution = solve_ok(input);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    let Answer::SystemSolution { assignments, .. } = &solution.answer else {
        panic!("expected system solution");
    };
    for (name, value) in [("x_1", 1), ("x_2", 2), ("x_3", 3), ("x_4", 4), ("x_5", 5)] {
        assert_eq!(
            assignments.get(&SymbolId::new(name)),
            Some(&Expr::int(value))
        );
    }

    let six = "{system({=({a+b+c+d+e+f},{6})},{=({b+c+d+e+f},{5})},\
        {=({c+d+e+f},{4})},{=({d+e+f},{3})},{=({e+f},{2})},{=({f},{1})})}";
    assert_eq!(
        solve(&expression(six), &Opts::default()),
        Err(Unsupported::OutOfScope("systems_over_5x5"))
    );
}

#[test]
fn compound_complex_arithmetic_emits_verified_intermediate_steps() {
    let cases = [
        ("{(1+imag({}))^10}", "{32*imag({})}"),
        (
            "{frac({(1+imag({})*root2({3}))},{(1-imag({}))})^20}",
            "{512-512*imag({})*root2({3})}",
        ),
        (
            "{frac({(2*root2({3})-2*imag({}))^2},{(3-3*imag({})*root2({3}))})}",
            "{frac({8},{3})}",
        ),
        (
            "{(-root2({2})+imag({})*root2({2}))^2*(root2({8})+imag({})*root2({8}))}",
            "{8*root2({2})-8*imag({})*root2({2})}",
        ),
        ("{abs({3+4*imag({})})^2}", "{25}"),
    ];
    for (input, expected) in cases {
        let solution = solve_ok(input);
        assert_eq!(solution.method, MethodId::ComplexArith, "{input}");
        assert!(solution.steps.len() >= 2, "{input}");
        for pair in solution.steps.windows(2) {
            assert_ne!(
                pair[0].rule.as_str(),
                pair[1].rule.as_str(),
                "{input}: duplicate consecutive rule {}",
                pair[0].rule
            );
        }
        assert_eq!(
            canon(&answer_expr(&solution)).unwrap(),
            canon(&expression(expected)).unwrap(),
            "{input}"
        );
        assert!(
            solution.steps.iter().all(|step| matches!(
                step.obligation,
                Obligation::ComplexIdentity { check_polar: false }
            )),
            "{input}"
        );
    }
}

#[test]
fn absolute_value_linear_limits_choose_the_local_branch() {
    let right = solve_answer("{lim_right({x},{3},{frac({x-3},{abs({x-3})})})}");
    assert_eq!(right.answer, Answer::Expr(Expr::int(1)));

    let left = solve_answer("{lim_left({x},{3},{frac({x-3},{abs({x-3})})})}");
    assert_eq!(left.answer, Answer::Expr(Expr::int(-1)));

    let two_sided = solve_answer("{lim({x},{3},{frac({x-3},{abs({x-3})})})}");
    assert_eq!(
        two_sided.answer,
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        }
    );

    let negative_infinity = solve_answer("{lim({x},{-3},{frac({x},{abs({x+3})})})}");
    assert_eq!(
        negative_infinity.answer,
        Answer::Diverges {
            kind: DivergenceKind::NegInfinity
        }
    );
    assert!(
        negative_infinity.alternatives.is_empty(),
        "no duplicate abs limit alternatives"
    );

    let nonzero_abs = solve_ok("{lim({x},{3},{abs({x-5})})}");
    assert_eq!(nonzero_abs.answer, Answer::Expr(Expr::int(2)));
    assert!(nonzero_abs.steps[0].detail.is_some());
}

#[test]
fn transcendental_and_radical_abs_limits_resolve_exact_local_sign() {
    for (input, expected) in [
        (
            "{lim_left({x},{0},{frac({abs({sin({x})})},{x})})}",
            Expr::int(-1),
        ),
        (
            "{lim({x},{0},{frac({abs({cos({x})-1})},{x^2})})}",
            Expr::rat(1, 2),
        ),
        (
            "{lim_left({x},{1},{frac({abs({ln({x})})},{x-1})})}",
            Expr::int(-1),
        ),
        (
            "{lim_right({x},{0},{frac({abs({frac({x},{1-1500000000*x^3})})},{x})})}",
            Expr::int(1),
        ),
        (
            "{lim_right({x},{0},{abs({root2({1-2048*x})-2})})}",
            Expr::int(1),
        ),
        (
            "{lim_right({x},{0},{frac({abs({root2({1+x})-root2({1+2*x})})},{x})})}",
            Expr::rat(1, 2),
        ),
    ] {
        let sol = solve_answer(input);
        assert_eq!(
            canon(&answer_expr(&sol)).unwrap(),
            canon(&expected).unwrap(),
            "{input}"
        );
    }
    let sin_two = solve_answer("{lim({x},{0},{frac({abs({sin({x})})},{x})})}");
    assert_eq!(
        sin_two.answer,
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        }
    );
    let sign_abs = "{lim_right({x},{0},{abs({sign({x})-frac({1},{3})})*frac({sin({x})},{x})})}";
    assert!(
        matches!(
            solve(&expression(sign_abs), &Opts::new()),
            Err(Unsupported::OutOfScope(_))
        ),
        "discontinuous sign inside abs must fail closed"
    );
}

#[test]
fn inverse_trig_and_nested_root_limits_use_verified_lhopital_steps() {
    let inverse_trig =
        solve_answer("{lim({x},{0},{frac({atan({x^2})},{asin({3*x})*sin({frac({x},{2})})})})}");
    assert_eq!(canon(&answer_expr(&inverse_trig)).unwrap(), Expr::rat(2, 3));
    assert!(
        inverse_trig.steps.len() >= 2,
        "multi-step lhopital for atan/asin"
    );

    let roots = solve_answer(
        "{lim({x},{1},{frac({1},{2*(1-root2({x}))}) - frac({1},{3*(1-root({3},{x}))})})}",
    );
    assert_eq!(canon(&answer_expr(&roots)).unwrap(), Expr::rat(1, 12));
    assert!(roots.steps.len() >= 2, "multi-step lhopital for root diff");

    let nested_diff =
        solve_answer("{lim({x},{0},{frac({frac({1},{x})-frac({1},{sin({x})})},{x})})}");
    assert_eq!(canon(&answer_expr(&nested_diff)).unwrap(), Expr::rat(-1, 6));
    assert!(nested_diff.steps.len() >= 2);

    let lhop = Opts::new().with_method(MethodId::LimitLHopital);
    let exp_inf = solve(&expression("{lim({x},{inf},{frac({x^2},{\\e^x})})}"), &lhop).unwrap();
    assert!(verify(&exp_inf).passed());
    assert_eq!(canon(&answer_expr(&exp_inf)).unwrap(), Expr::int(0));
    assert!(
        exp_inf
            .steps
            .iter()
            .filter(|s| s.rule.as_str() == "limit_lhopital")
            .count()
            >= 2,
        "x^2 / e^x must preserve multi-round L'Hopital"
    );
    for (input, expected) in [
        ("{lim({x},{0},{frac({atan({x})},{x})})}", Expr::int(1)),
        ("{lim({x},{0},{frac({asin({x})},{x})})}", Expr::int(1)),
    ] {
        let sol = solve(&expression(input), &lhop).unwrap();
        assert!(verify(&sol).passed(), "{input}");
        assert!(sol.steps.len() >= 2, "{input}: must not collapse to 1-step");
        assert_eq!(canon(&answer_expr(&sol)).unwrap(), expected);
    }
}

#[test]
fn abs_radical_quotient_is_verified_or_fails_closed() {
    let input = "{lim({x},{0},{frac({abs({root2({1+x})-1})},{x^2})})}";
    match solve(&expression(input), &Opts::new()) {
        Ok(solution) => {
            assert!(verify(&solution).passed(), "{input}");
            assert_eq!(
                solution.answer,
                Answer::Diverges {
                    kind: DivergenceKind::PosInfinity
                }
            );
        }
        Err(Unsupported::OutOfScope(_)) => {}
        Err(other) => panic!("unexpected error for {input}: {other:?}"),
    }
}
