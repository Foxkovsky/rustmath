//! Granular M2 radical, rational and linear-system step coverage.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, CalcKind, Confidence, Expr, MatrixStepKind, MethodId, Obligation, Opts, RelOp,
    RootVerdict, Solution, Step, StepDetail, SubProof, SubProofRole, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

const RADICAL_DIFFERENCE: &str = "{root2({2x-1})-root2({x-4})=2}";
const RADICAL_SINGLE: &str = "{root2({x+6})=x}";
const RATIONAL_SUM: &str = "{frac({1},{x-1})+frac({1},{x+1})=2}";
const SYSTEM_2X2: &str = "{system({=({3x-y},{7})},{=({2x+3y},{1})})}";
const SYSTEM_SWAP: &str = "{system({=({y},{2})},{=({x+y},{3})})}";
const NONLINEAR_CIRCLE_LINE: &str = "{system({=({x^2+y^2},{25})},{=({x+y},{7})})}";

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn reduced_proof(steps: &[Step]) -> Option<&SubProof> {
    for step in steps {
        if let Some(StepDetail::SubProof(proof)) = &step.detail
            && proof.role == SubProofRole::ReducedEquation
        {
            return Some(proof);
        }
        if let Some(found) = reduced_proof(&step.substeps) {
            return Some(found);
        }
    }
    None
}

fn roots(answer: &Answer) -> Vec<Expr> {
    match answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        other => panic!("expected root set, got {other:?}"),
    }
}

fn assert_chain(step: &Step, minimum: usize) {
    assert!(step.substeps.len() >= minimum, "{}", step.rule);
    assert_eq!(step.substeps[0].before, step.before);
    assert_eq!(step.substeps.last().unwrap().after, step.after);
    for pair in step.substeps.windows(2) {
        assert_eq!(pair[0].after, pair[1].before);
        assert_ne!(pair[0].before.to_string(), pair[0].after.to_string());
    }
}

#[test]
fn two_radical_raise_has_verified_substeps() {
    let solution = solved(RADICAL_DIFFERENCE);
    let step = step_by_rule(&solution, "kernel_raise_both_sides");
    assert_chain(step, 3);
    assert_eq!(
        step.substeps.last().unwrap().after.to_string(),
        "x^2 - 18x + 65 = 0"
    );
}

#[test]
fn two_radical_nests_the_reduced_equation_proof() {
    let solution = solved(RADICAL_DIFFERENCE);
    let proof = reduced_proof(&solution.steps).expect("reduced-equation sub-proof");
    assert!(proof.problem.to_string().contains("x^2 - 18x + 65"));
    let mut found = roots(&proof.answer);
    found.sort();
    assert_eq!(found, vec![Expr::int(5), Expr::int(13)]);
    let terminal = solution
        .steps
        .iter()
        .position(|step| matches!(step.obligation, Obligation::DomainFilter { .. }))
        .expect("terminal filter");
    let nested = solution
        .steps
        .iter()
        .position(|step| matches!(step.detail, Some(StepDetail::SubProof(_))))
        .expect("sub-proof step");
    assert!(nested < terminal);
}

#[test]
fn single_radical_chains_squaring_and_collection() {
    let solution = solved(RADICAL_SINGLE);
    let step = step_by_rule(&solution, "kernel_raise_both_sides");
    assert_chain(step, 2);
    let proof = reduced_proof(&solution.steps).expect("reduced-equation sub-proof");
    let mut found = roots(&proof.answer);
    found.sort();
    assert_eq!(found, vec![Expr::int(-2), Expr::int(3)]);
}

#[test]
fn single_radical_filters_the_extraneous_root() {
    let solution = solved(RADICAL_SINGLE);
    assert_eq!(roots(&solution.answer), vec![Expr::int(3)]);
    let checks = solution
        .steps
        .iter()
        .find_map(|step| match &step.detail {
            Some(StepDetail::RootChecks(checks)) => Some(checks),
            _ => None,
        })
        .expect("root checks");
    let extraneous = checks
        .iter()
        .find(|item| item.candidate == Expr::int(-2))
        .expect("candidate -2");
    assert_eq!(extraneous.verdict, RootVerdict::ExtraneousMismatch);
}

#[test]
fn rational_equation_nests_the_reduced_equation_proof() {
    let solution = solved(RATIONAL_SUM);
    let proof = reduced_proof(&solution.steps).expect("reduced-equation sub-proof");
    assert_eq!(proof.target_vars, vec![SymbolId::new("x")]);
    let terminal = solution
        .steps
        .iter()
        .position(|step| matches!(step.obligation, Obligation::DomainFilter { .. }))
        .expect("terminal filter");
    let nested = solution
        .steps
        .iter()
        .position(|step| matches!(step.detail, Some(StepDetail::SubProof(_))))
        .expect("sub-proof step");
    assert!(nested < terminal);
}

#[test]
fn cramer_determinants_show_arithmetic_chains() {
    let opts = Opts::new()
        .with_method(MethodId::SystemCramer)
        .with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let solution = solve(&expression(SYSTEM_2X2), &opts).unwrap();
    assert!(verify(&solution).passed());
    let step = step_by_rule(&solution, "system_cramer");
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        panic!("missing determinant calculations");
    };
    assert!(lines.len() >= 3);
    assert!(
        lines
            .iter()
            .all(|line| matches!(line.kind, CalcKind::Det) && line.chain.len() >= 3)
    );
}

#[test]
fn cramer_ratios_show_the_division_chain() {
    let opts = Opts::new()
        .with_method(MethodId::SystemCramer)
        .with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let solution = solve(&expression(SYSTEM_2X2), &opts).unwrap();
    let ratios: Vec<_> = solution
        .steps
        .iter()
        .filter_map(|step| match &step.detail {
            Some(StepDetail::Calculations(lines)) => Some(lines),
            _ => None,
        })
        .flat_map(|lines| lines.iter())
        .filter(|line| matches!(line.kind, CalcKind::ExprChain) && line.lhs.is_some())
        .collect();
    assert_eq!(ratios.len(), 2);
    for line in ratios {
        assert!(line.chain.len() >= 2);
        assert_ne!(
            line.chain.first().unwrap().to_string(),
            line.chain.last().unwrap().to_string()
        );
    }
}

fn has_rule(solution: &Solution, rule: &str) -> bool {
    solution.steps.iter().any(|step| step.rule.as_str() == rule)
}

fn if_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn calculation_lines(step: &Step) -> &[math_core::ast::CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        _ => panic!("missing calculations for {}", step.rule),
    }
}

fn assert_interval_sign_terminal(solution: &Solution) {
    assert!(matches!(
        solution.steps.last().map(|step| &step.obligation),
        Some(Obligation::IntervalSignProof)
    ));
}

#[test]
fn polynomial_inequality_shows_factor_critical_and_sample_steps() {
    let solution = solved("{x^2-5x+6<0}");
    assert!(has_rule(&solution, "ineq_factor_poly"));
    let critical = if_rule(&solution, "ineq_find_critical_points");
    assert_eq!(calculation_lines(critical).len(), 2);
    let tests = if_rule(&solution, "ineq_test_intervals");
    assert!(!calculation_lines(tests).is_empty());
    assert_interval_sign_terminal(&solution);
}

#[test]
fn rational_inequality_marks_poles_and_samples() {
    let solution = solved("{frac({x^2-4},{x-1})>=0}");
    assert!(has_rule(&solution, "ineq_find_critical_points"));
    assert!(has_rule(&solution, "ineq_test_intervals"));
    assert_interval_sign_terminal(&solution);
}

#[test]
fn absolute_value_inequality_shows_boundaries_and_samples() {
    let solution = solved("{abs({2x+1})<=5}");
    let critical = if_rule(&solution, "ineq_find_critical_points");
    let values: Vec<_> = calculation_lines(critical)
        .iter()
        .map(|line| line.chain.last().unwrap().to_string())
        .collect();
    assert_eq!(values, vec!["-3", "-1/2", "2"]);
    for (line, value) in calculation_lines(critical).iter().zip([-5, 0, 5]) {
        let quotient = Expr::mul(vec![
            Expr::add(vec![Expr::int(value), Expr::int(-1)]),
            Expr::pow(Expr::int(2), Expr::int(-1)),
        ]);
        assert_eq!(line.chain[0], quotient);
    }
    let tests = if_rule(&solution, "ineq_test_intervals");
    assert!(calculation_lines(tests).len() >= 2);
    assert_interval_sign_terminal(&solution);
}

#[test]
fn linear_absolute_value_checks_the_breakpoint_and_sample_values_independently() {
    for problem in ["{abs({2x+1})<=5}", "{5<abs({1-2x})}"] {
        let solution = solved(problem);
        for rule in ["ineq_find_critical_points", "ineq_test_intervals"] {
            let mut corrupted = solution.clone();
            let step = corrupted
                .steps
                .iter_mut()
                .find(|s| s.rule.as_str() == rule)
                .unwrap();
            let Some(StepDetail::Calculations(lines)) = &mut step.detail else {
                panic!("expected calculations for {rule}");
            };
            lines[1].chain = vec![Expr::int(42)];
            assert!(!verify(&corrupted).passed(), "{problem}: {rule}");
        }
        let mut swapped = solution.clone();
        let samples = swapped
            .steps
            .iter_mut()
            .find(|s| s.rule.as_str() == "ineq_test_intervals")
            .unwrap();
        let Some(StepDetail::Calculations(lines)) = &mut samples.detail else {
            panic!("missing samples")
        };
        lines.swap(1, 2);
        assert!(
            !verify(&swapped).passed(),
            "each sample must lie in its own interval"
        );
    }
}

#[test]
fn radical_inequality_guards_the_domain_and_tests_intervals() {
    let solution = solved("{root2({x+2})>x}");
    assert!(has_rule(&solution, "ineq_radical_domain"));
    let critical = if_rule(&solution, "ineq_find_critical_points");
    let values: Vec<_> = calculation_lines(critical)
        .iter()
        .filter(|line| line.lhs.is_some())
        .map(|line| line.chain[0].to_string())
        .collect();
    assert_eq!(values, vec!["2"], "the domain endpoint is not a zero");
    let rows = calculation_lines(critical);
    assert!(
        rows.iter()
            .any(|row| row.chain == [Expr::rel(RelOp::Lt, Expr::int(-1), Expr::int(0))])
    );
    let Some(StepDetail::SignChart { points, .. }) = &solution.steps.last().unwrap().detail else {
        panic!("missing sign chart");
    };
    assert_eq!(points[0].value, Expr::int(-2));
    assert!(points[0].included && !points[1].included);
    assert!(has_rule(&solution, "ineq_test_intervals"));
    assert_interval_sign_terminal(&solution);
}

#[test]
fn radical_boundaries_reject_a_wrong_guard_root_and_sign_chart_endpoint() {
    for input in ["{root2({x+2})>x}", "{x<root2({x+2})}"] {
        let solution = solved(input);
        for i in 0..3 {
            let mut forged = solution.clone();
            let step = forged
                .steps
                .iter_mut()
                .find(|s| s.rule.as_str() == "ineq_find_critical_points")
                .unwrap();
            let Some(StepDetail::Calculations(rows)) = &mut step.detail else {
                panic!("missing rows")
            };
            rows[i].chain = vec![Expr::int(-2)];
            assert!(!verify(&forged).passed(), "{input}: accepted row {i}");
        }
        for swap in [false, true] {
            let mut bad_sample = solution.clone();
            let step = bad_sample
                .steps
                .iter_mut()
                .find(|s| s.rule.as_str() == "ineq_test_intervals")
                .unwrap();
            let Some(StepDetail::Calculations(rows)) = &mut step.detail else {
                panic!("missing samples")
            };
            if swap {
                rows.swap(0, 1);
            } else {
                rows[0].chain = vec![Expr::int(31)];
            }
            assert!(
                !verify(&bad_sample).passed(),
                "{input}: bad samples, swap={swap}"
            );
        }
        let mut renamed = solution.clone();
        let Some(StepDetail::SignChart { var, .. }) = &mut renamed.steps.last_mut().unwrap().detail
        else {
            panic!("missing chart")
        };
        *var = SymbolId::new("z");
        assert!(!verify(&renamed).passed(), "{input}: wrong chart variable");
        let mut wrong = solution;
        let Some(StepDetail::SignChart { points, .. }) =
            &mut wrong.steps.last_mut().unwrap().detail
        else {
            panic!("missing chart")
        };
        points[0].included = false;
        assert!(!verify(&wrong).passed(), "{input}: removed valid endpoint");
    }
}

#[test]
fn exponential_inequality_rewrites_to_a_common_base() {
    let solution = solved("{2^x>8}");
    assert!(has_rule(&solution, "ineq_exp_same_base"));
    let compare = if_rule(&solution, "ineq_exp_compare_exponents");
    assert!(calculation_lines(compare).len() >= 2);
    assert_interval_sign_terminal(&solution);
}

fn gaussian_solution(input: &str) -> Solution {
    let opts = Opts::new()
        .with_method(MethodId::SystemGaussian)
        .with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let solution = solve(&expression(input), &opts).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    solution
}

#[test]
fn gaussian_elimination_emits_explicit_row_operations() {
    let solution = gaussian_solution(SYSTEM_2X2);
    assert!(has_rule(&solution, "system_row_scale"));
    assert!(has_rule(&solution, "system_row_add"));
    let scale = if_rule(&solution, "system_row_scale");
    assert_eq!(scale.args.len(), 2);
    assert!(matches!(
        scale.obligation,
        Obligation::MatrixStep {
            kind: MatrixStepKind::RowOp
        }
    ));
    let add = if_rule(&solution, "system_row_add");
    assert_eq!(add.args.len(), 3);
    assert!(matches!(add.args[2], Expr::Rat(_) | Expr::Int(_)));
}

#[test]
fn gaussian_swap_names_both_rows() {
    let solution = gaussian_solution(SYSTEM_SWAP);
    let step = if_rule(&solution, "system_row_swap");
    assert_eq!(step.args, vec![Expr::int(1), Expr::int(2)]);
}

#[test]
fn nonlinear_system_nests_a_real_reduced_equation_proof() {
    let solution = solved(NONLINEAR_CIRCLE_LINE);
    let step = step_by_rule(&solution, "system_nonlinear_solve_reduced");
    assert_eq!(step.args, vec![Expr::Symbol(SymbolId::new("y"))]);
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        panic!("missing reduced-equation sub-proof");
    };
    assert_eq!(proof.role, SubProofRole::ReducedEquation);
    assert!(
        proof.steps.len() > 1,
        "a one-step placeholder is not a real sub-proof"
    );
    assert!(
        !proof
            .steps
            .iter()
            .any(|inner| inner.rule.as_str() == "kernel_verify_answer")
    );
    let mut found = roots(&proof.answer);
    found.sort();
    assert_eq!(found, vec![Expr::int(3), Expr::int(4)]);
}

#[test]
fn nonlinear_system_back_substitution_lists_every_coordinate() {
    let solution = solved(NONLINEAR_CIRCLE_LINE);
    let step = step_by_rule(&solution, "system_nonlinear_back_sub");
    let lines = calculation_lines(step);
    let labels: Vec<_> = lines
        .iter()
        .map(|line| line.lhs.as_ref().unwrap().to_string())
        .collect();
    assert_eq!(labels, vec!["x_1", "y_1", "x_2", "y_2"]);
    let values: Vec<_> = lines
        .iter()
        .map(|line| line.chain.last().unwrap().clone())
        .collect();
    assert_eq!(
        values,
        vec![Expr::int(3), Expr::int(4), Expr::int(4), Expr::int(3)]
    );
    assert!(
        lines
            .iter()
            .all(|line| matches!(line.kind, CalcKind::ExprChain))
    );
    assert_eq!(lines[0].chain[0], expression("{7-4}"));
    assert_eq!(lines[2].chain[0], expression("{7-3}"));
}
