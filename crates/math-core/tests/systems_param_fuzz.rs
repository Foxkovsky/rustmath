//! End-to-end coverage for 3x3 and fuzz-checked single-parameter linear systems (M2-13b).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#[path = "support/branch_witness.rs"]
mod branch_witness;
#[path = "support/system_witness.rs"]
mod system_witness;
use branch_witness::{branches, expr, matching, values};
use math_core::ast::{Answer, SymbolId, Unsupported};
use math_core::num::{Int, Rat};
use system_witness::{assert_branch_matches_numeric, opts, solve_system};

use math_core::{solve, verify};
use std::collections::BTreeMap;

const LINEAR_3X3: &str = "{system({=({a*x+y+z},{1})},{=({x+y},{2})},{=({y+z},{1})})}";
const QUADRATIC_3X3: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})},{=({z},{a})})}";

fn rational(num: i64, den: i64) -> Rat {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).unwrap()
}

fn linear_congruential(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed >> 33
}

#[test]
fn linear_det_has_two_branches() {
    assert_eq!(
        branches(&solve_system(LINEAR_3X3, &["x", "y", "z"])).len(),
        2
    );
}

#[test]
fn linear_det_verifies_with_two_reports() {
    let report = verify(&solve_system(LINEAR_3X3, &["x", "y", "z"]));
    assert!(report.passed());
    assert_eq!(report.branch_reports.len(), 2);
}

#[test]
fn linear_det_at_zero_has_free_z() {
    let solution = solve_system(LINEAR_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", 0)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert_eq!(free_vars, &[SymbolId::new("z")]);
}

#[test]
fn linear_det_witness_answers_match_numeric() {
    let solution = solve_system(LINEAR_3X3, &["x", "y", "z"]);
    let problem = expr(LINEAR_3X3);
    for a in [0, 1, -2] {
        let bindings = values(&[("a", a)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y", "z"],
        );
    }
}

#[test]
fn quadratic_det_has_three_branches() {
    assert_eq!(
        branches(&solve_system(QUADRATIC_3X3, &["x", "y", "z"])).len(),
        3
    );
}

#[test]
fn quadratic_det_verifies_with_three_reports() {
    let report = verify(&solve_system(QUADRATIC_3X3, &["x", "y", "z"]));
    assert!(report.passed());
    assert_eq!(report.branch_reports.len(), 3);
}

#[test]
fn quadratic_det_at_one_has_free_y() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
}

#[test]
fn quadratic_det_at_minus_one_no_solution() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", -1)]));
    assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
}

#[test]
fn quadratic_det_generic_is_unique() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", 2)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert!(free_vars.is_empty());
}

#[test]
fn quadratic_det_witness_answers_match_numeric() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let problem = expr(QUADRATIC_3X3);
    for a in [1, -1, 2] {
        let bindings = values(&[("a", a)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y", "z"],
        );
    }
}

#[test]
fn multi_param_determinant_is_a_case_not_an_exclusion() {
    let input = "{system({=({a*x+b*y},{1})},{=({x+y},{2})})}";
    let solution = solve_system(input, &["x", "y"]);
    assert!(verify(&solution).passed());
    assert!(solution.domain.constraints.is_empty());
    let problem = expr(input);
    let params = [-2, -1, 0, 1, 2].map(|n| rational(n, 2));
    for a in &params {
        for b in &params {
            let bindings = BTreeMap::from([
                (SymbolId::new("a"), a.clone()),
                (SymbolId::new("b"), b.clone()),
            ]);
            let branch = matching(branches(&solution), &bindings);
            // The exceptional fiber at a=b=1/2 is a line. All other
            // points on that diagonal give inconsistent equations.
            match &*branch.answer {
                Answer::SystemSolution { free_vars, .. } if a != b => assert!(free_vars.is_empty()),
                Answer::SystemSolution { free_vars, .. } if *a == rational(1, 2) => {
                    assert_eq!(free_vars, &[SymbolId::new("y")])
                }
                Answer::NoSolution { .. } => assert!(a == b && *a != rational(1, 2)),
                _ => panic!("wrong answer at {a:?}, {b:?}"),
            }
            assert_branch_matches_numeric(branch, &problem, &bindings, &["x", "y"]);
        }
    }
}

#[test]
fn polynomial_det_over_budget_rejected() {
    assert_eq!(
        solve(
            &expr("{system({=({a^3*x},{1})},{=({a^3*y},{1})},{=({a^3*z},{1})})}"),
            &opts(&["x", "y", "z"])
        ),
        Err(Unsupported::OutOfScope("det_irreducible_over_q"))
    );
}

#[test]
fn every_branch_answer_is_flat() {
    for (input, vars) in [
        (LINEAR_3X3, &["x", "y", "z"][..]),
        (QUADRATIC_3X3, &["x", "y", "z"][..]),
    ] {
        let solution = solve_system(input, vars);
        for branch in branches(&solution) {
            assert!(!matches!(&*branch.answer, Answer::Conditional { .. }));
        }
    }
}

#[test]
fn non_integer_rational_det_roots_verify() {
    let solution = solve_system("{system({=({2a*x+y},{1})},{=({x+2a*y},{1})})}", &["x", "y"]);
    assert!(verify(&solution).passed());
    assert_eq!(branches(&solution).len(), 3);
}

#[test]
fn instantiation_fuzz_200() {
    let flagships = "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}";
    let solution = solve_system(flagships, &["x", "y"]);
    let problem = expr(flagships);
    let mut seed = 0x5eed_2026;
    let mut checked = 0;
    while checked < 200 {
        let numerator = i64::try_from(linear_congruential(&mut seed) % 41).unwrap() - 20;
        let denominator = i64::try_from(linear_congruential(&mut seed) % 7).unwrap() + 1;
        let value = rational(numerator, denominator);
        if value == Rat::from_i64(1) || value == Rat::from_i64(-1) {
            continue;
        }
        let bindings = BTreeMap::from([(SymbolId::new("a"), value)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y"],
        );
        checked += 1;
    }
}
