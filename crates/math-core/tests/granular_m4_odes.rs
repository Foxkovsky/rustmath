//! Granular derivation spine for first- and second-order ODE traces.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Expr, Obligation, OdeForm, OdeStepKind, Opts, Solution, Step, StepDetail, StepKind,
    SubProofRole,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solved(input: &str) -> Solution {
    let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let solution = solve(&problem, &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    solution
}

fn rules(solution: &Solution) -> Vec<&str> {
    solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect()
}

fn by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule} in {:?}", rules(solution)))
}

fn calc_names(step: &Step) -> Vec<String> {
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        panic!("missing calculations on {}", step.rule);
    };
    lines
        .iter()
        .filter_map(|line| line.lhs.as_ref().map(ToString::to_string))
        .collect()
}

fn assert_no_repeat(rules: &[&str]) {
    for pair in rules.windows(2) {
        assert_ne!(pair[0], pair[1], "repeated consecutive rule in {rules:?}");
    }
}

#[test]
fn first_order_separable_has_distinct_phase_rules() {
    let solution = solved("{derivation_diff({x},{y})-2*y=0}");
    let rules = rules(&solution);
    assert_no_repeat(&rules);
    assert!(rules.contains(&"ode_sep_separate"), "{rules:?}");
    assert!(rules.contains(&"ode_sep_integrate"), "{rules:?}");
    assert_eq!(rules.last(), Some(&"ode_first_separable"));
}

#[test]
fn second_order_homogeneous_shows_characteristic_equation() {
    let solution = solved("{nderivation_diff({x},{2},{y})+4*y=0}");
    let rules = rules(&solution);
    assert_eq!(
        rules,
        [
            "ode_char_equation",
            "ode_second_const_coeff",
            "ode_second_general"
        ]
    );
    let step = by_rule(&solution, "ode_char_equation");
    assert_eq!(step.kind, StepKind::Conclusion);
    assert_eq!(step.obligation, Obligation::EqAddSub);
    assert_eq!(calc_names(step), ["D", "alpha", "beta"]);
    assert_eq!(
        solution.steps.last().unwrap().obligation,
        Obligation::OdeCheck {
            form: OdeForm::Explicit
        }
    );
    let Some(StepDetail::SubProof(proof)) = &by_rule(&solution, "ode_second_const_coeff").detail
    else {
        panic!("missing characteristic sub-proof");
    };
    assert_eq!(proof.role, SubProofRole::OdeCharPoly);
}

#[test]
fn second_order_distinct_roots_show_discriminant_and_roots() {
    let solution = solved("{nderivation_diff({x},{2},{y})-3*derivation_diff({x},{y})+2*y=0}");
    assert_no_repeat(&rules(&solution));
    let step = by_rule(&solution, "ode_char_equation");
    assert_eq!(calc_names(step), ["D", "r_1", "r_2"]);
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        panic!("missing calculations");
    };
    let roots: Vec<&Expr> = lines[1..]
        .iter()
        .filter_map(|line| line.chain.last())
        .collect();
    assert_eq!(roots, [&Expr::int(2), &Expr::int(1)]);
    let Some(Obligation::OdeStep { kind, .. }) =
        Some(&by_rule(&solution, "ode_second_const_coeff").obligation)
    else {
        panic!("missing homogeneous step");
    };
    assert!(matches!(kind, OdeStepKind::CharPolyHomogeneous { .. }));
}
