//! Granular function-analysis and derivative-rule step chains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, CalcKind, CalcLine, Confidence, Expr, Obligation, Opts, Solution, Step,
    StepDetail, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> Solution {
    let solution = solve(&expression(input), opts).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn analysis_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}

fn rules(solution: &Solution) -> Vec<&str> {
    solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect()
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn calculations(step: &Step) -> &[CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn answer_expr(solution: &Solution) -> &Expr {
    match &solution.answer {
        Answer::Expr(expr) => expr,
        other => panic!("expected expression answer: {other:?}"),
    }
}

#[test]
fn function_analysis_splits_into_three_textbook_steps() {
    for input in ["{y=x^3-6*x^2+9*x}", "{y=(2*x-1)/(x+3)}", "{y=ln({x+2})}"] {
        let solution = solved(input, &analysis_opts());
        assert_eq!(
            rules(&solution),
            [
                "func_domain_intercepts",
                "func_deriv_extrema",
                "func_analyze_properties"
            ],
            "{input}"
        );
        assert!(
            matches!(solution.answer, Answer::FunctionAnalysis(_)),
            "{input}"
        );
    }
}

#[test]
fn intercept_step_lists_f_of_zero_and_roots() {
    let solution = solved("{y=x^2-4}", &analysis_opts());
    let step = step_by_rule(&solution, "func_domain_intercepts");
    let lines = calculations(step);
    assert_eq!(lines.len(), 3, "expected f(0) plus two roots: {lines:?}");
    assert_eq!(lines[0].lhs, Some(Expr::Symbol(SymbolId::new("f_0"))));
    assert_eq!(lines[0].chain, vec![Expr::int(-4)]);
    assert_eq!(lines[1].lhs, Some(Expr::Symbol(SymbolId::new("x_1"))));
    assert!(lines.iter().all(|line| line.kind == CalcKind::ExprChain));
}

#[test]
fn derivative_step_carries_verified_deriv_line() {
    let solution = solved("{y=x^2-4}", &analysis_opts());
    let step = step_by_rule(&solution, "func_deriv_extrema");
    let line = calculations(step)
        .iter()
        .find(|line| line.kind == CalcKind::Deriv)
        .expect("derivative calculation line");
    assert!(line.formula.is_some());
    assert!(!line.chain.is_empty());
}

#[test]
fn quotient_rule_shows_evaluated_terms_before_simplifying() {
    let solution = solved("{derivation_prime({frac({ln({x})},{x})})}", &Opts::new());
    assert_eq!(
        rules(&solution),
        ["deriv_quotient", "deriv_eval_terms", "deriv_simplify"]
    );
    let evaluated = step_by_rule(&solution, "deriv_eval_terms");
    assert_eq!(evaluated.obligation, Obligation::DerivStep);
    assert_ne!(&evaluated.after, answer_expr(&solution));
    assert_ne!(&evaluated.before, &evaluated.after);
    let final_step = step_by_rule(&solution, "deriv_simplify");
    assert_eq!(final_step.after, *answer_expr(&solution));
    assert_eq!(final_step.obligation, Obligation::DerivativeCheck);
}

#[test]
fn sum_rule_uses_multi_term_wording_without_extra_step() {
    let solution = solved("{derivation_prime({x^3+2*x})}", &Opts::new());
    assert_eq!(rules(&solution), ["deriv_sum", "deriv_simplify"]);
}
