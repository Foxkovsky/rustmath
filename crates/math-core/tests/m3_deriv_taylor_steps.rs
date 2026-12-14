//! Visible intermediate steps for chain/sum derivatives, Taylor coefficients, and gradients.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{CalcKind, CalcLine, Confidence, Expr, Opts, Solution, Step, StepDetail};
use math_core::display_ast::expr_to_display;
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn rules(solution: &Solution) -> Vec<&str> {
    solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect()
}

fn calculations(step: &Step) -> &[CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn first_deriv_line(lines: &[CalcLine]) -> &CalcLine {
    lines
        .iter()
        .find(|line| line.kind == CalcKind::Deriv)
        .expect("derivative calculation line")
}

#[test]
fn nested_chain_power_and_sqrt_exponential_steps_are_clean() {
    let power = solved("{derivation_prime({(1+4*x^2)^3})}");
    let power_rules = rules(&power);
    assert!(power_rules.contains(&"deriv_chain"), "{power_rules:?}");
    assert!(power_rules.contains(&"deriv_eval_terms"), "{power_rules:?}");
    assert!(power_rules.contains(&"deriv_simplify"), "{power_rules:?}");
    assert!(power.steps.len() >= 3, "{power_rules:?}");

    let radical = solved("{derivation_prime({root2({1-exp({-x^2})})})}");
    let radical_rules = rules(&radical);
    assert!(radical_rules.contains(&"deriv_chain"), "{radical_rules:?}");
    assert!(radical.steps.len() >= 2, "{radical_rules:?}");
    for step in &radical.steps {
        assert_ne!(
            expr_to_display(&step.before),
            expr_to_display(&step.after),
            "display no-op on {}",
            step.rule
        );
    }
}

#[test]
fn scaled_cosine_shows_evaluated_terms() {
    let solution = solved("{derivation_prime({6*cos({frac({2*x},{3})})})}");
    let rules = rules(&solution);
    assert!(rules.contains(&"deriv_eval_terms"), "{rules:?}");
    assert!(solution.steps.len() >= 3, "{rules:?}");
}

#[test]
fn radical_quotient_shows_evaluated_terms() {
    let solution = solved("{derivation_prime({root2({frac({1-x^2},{1+x^2})})})}");
    let rules = rules(&solution);
    assert!(rules.contains(&"deriv_chain"), "{rules:?}");
    assert!(rules.contains(&"deriv_eval_terms"), "{rules:?}");
    assert!(solution.steps.len() >= 3, "{rules:?}");
}

#[test]
fn sum_of_rational_composites_shows_evaluated_terms() {
    let solution = solved("{derivation_prime({frac({2},{2*x-1})-frac({1},{x})})}");
    let rules = rules(&solution);
    assert!(rules.contains(&"deriv_eval_terms"), "{rules:?}");
    assert!(solution.steps.len() >= 3, "{rules:?}");
}

#[test]
fn variable_power_shows_logarithmic_calculation() {
    let solution = solved("{derivation_prime({x^x})}");
    let lines = calculations(solution.steps.last().expect("at least the conclusion step"));
    let line = first_deriv_line(lines);
    assert!(matches!(line.formula, Some(Expr::Deriv { .. })), "{line:?}");
    assert!(!line.chain.is_empty(), "{line:?}");
}

#[test]
fn taylor_shows_symbolic_derivatives_within_line_budget() {
    for input in [
        "{taylor({frac({x},{x-1})},{x},{2},{3})}",
        "{taylor({tan({x})},{x},{0},{2})}",
    ] {
        let solution = solved(input);
        let lines = calculations(solution.steps.last().expect("conclusion step"));
        assert!(lines.len() <= 6, "{input}: {} lines", lines.len());
        assert!(
            lines.iter().any(|line| line.kind == CalcKind::Deriv
                && matches!(line.formula, Some(Expr::Deriv { .. }))),
            "{input}: {lines:?}"
        );
    }
    for non_smooth in [
        "{taylor({abs({x})^3},{x},{1},{2})}",
        "{taylor({root2({x^2+2*x+1})},{x},{1},{2})}",
    ] {
        let _ = solved(non_smooth);
    }
    let high_order = solved("{taylor({exp({x})},{x},{0},{7})}");
    let lines = calculations(high_order.steps.last().expect("conclusion step"));
    assert_eq!(lines.len(), 8, "all c_0..c_7 coefficients preserved");
}

#[test]
fn simple_radical_chain_has_no_display_duplicate_conclusion() {
    for input in [
        "{derivation_prime({root2({3*x+1})})}",
        "{derivation_prime({root2({x+1})})}",
    ] {
        let solution = solved(input);
        for step in &solution.steps {
            assert_ne!(
                expr_to_display(&step.before),
                expr_to_display(&step.after),
                "{input}: display no-op on {}",
                step.rule
            );
        }
    }
}

#[test]
fn gradient_partials_show_distinct_rule_expansion_before_simplifying() {
    for input in [
        "{grad({frac({x+y},{x-y})},{x},{y})}",
        "{grad({(2*x+3*y)^4},{x},{y})}",
        "{grad({ln({3*x^2+2*x*y+3*y^2})},{x},{y})}",
        "{grad({tan({2*x^2*y^2})},{x},{y})}",
    ] {
        let solution = solved(input);
        let lines = calculations(solution.steps.last().expect("conclusion step"));
        assert_eq!(lines.len(), 2, "{input}");
        for line in lines {
            assert_eq!(line.kind, CalcKind::Deriv, "{input}: {line:?}");
            assert!(line.chain.len() >= 2, "{input}: {line:?}");
            assert_ne!(
                expr_to_display(&line.chain[0]),
                expr_to_display(&line.chain[1]),
                "{input}: collapsed display chain"
            );
        }
    }
    for input in [
        "{grad({x*exp({-x*y})},{x},{y})}",
        "{grad({ln({x^2+y^2})},{x},{y})}",
    ] {
        let solution = solved(input);
        for line in calculations(solution.steps.last().expect("conclusion step")) {
            for pair in line.chain.windows(2) {
                assert_ne!(expr_to_display(&pair[0]), expr_to_display(&pair[1]));
            }
        }
    }
}
