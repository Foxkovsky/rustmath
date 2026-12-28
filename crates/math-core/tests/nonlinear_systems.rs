//! End-to-end and adversarial coverage for multi-solution nonlinear systems.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, MethodId, Opts, Solution, StepDetail, SymbolId,
    VerifyFailure,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_ok(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::default()).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    assert_eq!(solution.method, MethodId::SystemNonlinear, "{input}");
    solution
}

fn tuples(solution: &Solution) -> &[BTreeMap<SymbolId, Expr>] {
    match &solution.answer {
        Answer::SolutionTuples { tuples, .. } => tuples,
        other => panic!("expected solution tuples, got {other:?}"),
    }
}

fn pair(tuple: &BTreeMap<SymbolId, Expr>, first: &str, second: &str) -> (Expr, Expr) {
    let read = |name: &str| {
        tuple
            .get(&SymbolId::new(name))
            .cloned()
            .unwrap_or_else(|| panic!("missing {name}"))
    };
    (read(first), read(second))
}

fn assert_pairs(solution: &Solution, expected: &[(i64, i64)]) {
    let actual = tuples(solution)
        .iter()
        .map(|tuple| {
            let (x, y) = pair(tuple, "x", "y");
            (x.to_string(), y.to_string())
        })
        .collect::<Vec<_>>();
    let expected = expected
        .iter()
        .map(|(x, y)| (x.to_string(), y.to_string()))
        .collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

#[test]
fn circle_and_line_has_two_ordered_tuples() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{7})})}");
    assert_pairs(&solution, &[(3, 4), (4, 3)]);
}

const CIRCLE: &str = "{system({=({x^2+y^2},{25})},{=({x-y},{1})})}";

#[test]
fn substitution_binds_the_pivot_and_the_unexpanded_second_equation() {
    let solution = solve_ok(CIRCLE);
    for index in 0..2 {
        let mut forged = solution.clone();
        let Some(StepDetail::Calculations(lines)) = &mut forged.steps[0].detail else {
            panic!("missing substitution")
        };
        assert_eq!(lines.len(), 2);
        lines[index].chain = vec![expression("{y=9}")];
        assert!(!verify(&forged).passed(), "accepted unrelated row {index}");
    }
    let mut missing = solution;
    missing.steps[0].detail = None;
    assert!(!verify(&missing).passed());
}

#[test]
fn valid_but_incomplete_pairs_and_foreign_reduced_proofs_are_rejected() {
    let mut missing = solve_ok(CIRCLE);
    let Answer::SolutionTuples { tuples, .. } = &mut missing.answer else {
        panic!("missing pairs")
    };
    tuples.pop();
    let Some(StepDetail::Calculations(rows)) = &mut missing.steps[2].detail else {
        panic!("back substitution")
    };
    rows.truncate(2);
    assert!(
        !verify(&missing).passed(),
        "valid first pair is not the entire solution"
    );
    let mut foreign = solve_ok(CIRCLE);
    let other = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{7})})}");
    foreign.steps[1].detail.clone_from(&other.steps[1].detail);
    assert!(
        !verify(&foreign).passed(),
        "accepted roots of a different polynomial"
    );
}

#[test]
fn back_substitution_rejects_an_unrelated_calculation_with_the_same_value() {
    let mut solution = solve_ok(CIRCLE);
    let Some(StepDetail::Calculations(rows)) = &mut solution.steps[2].detail else {
        panic!("missing back substitution")
    };
    assert_eq!(rows[0].chain.last(), Some(&Expr::int(-3)));
    rows[0].chain = vec![expression("{5-8}"), Expr::int(-3)];
    assert!(!verify(&solution).passed());
}

#[test]
fn parabola_and_line_substitutes_the_linear_member() {
    let solution = solve_ok("{system({=({y},{x^2-1})},{=({y},{2x+2})})}");
    assert_pairs(&solution, &[(-1, 0), (3, 8)]);
    let Some(StepDetail::Calculations(rows)) = &solution.steps[0].detail else {
        panic!("missing substitution");
    };
    assert_eq!(rows[0].chain, vec![expression("{2+2x}")]);
}

#[test]
fn renaming_a_reduction_cannot_skip_verification_of_the_substitution() {
    let mut solution = solve_ok(CIRCLE);
    solution.steps[0].rule = math_core::RuleId::new("sys_nonlinear_symmetric");
    solution.steps[0].detail = None;
    assert!(!verify(&solution).passed());
}

#[test]
fn cancelled_factors_still_exclude_candidates_from_a_substituted_equation() {
    let solution = solve_ok("{system({x=y},{frac({(x-1)^2*(x-2)},{x-1})=0})}");
    assert_pairs(&solution, &[(2, 2)]);
    let mut forged = solution;
    forged.domain.constraints.clear();
    assert!(!verify(&forged).passed());
}

#[test]
fn a_cancelled_pole_may_exclude_every_candidate() {
    let solution = solve_ok("{system({x=y},{frac({(x-1)^2},{x-1})=0})}");
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
    let Some(StepDetail::SubProof(proof)) = &solution.steps[1].detail else {
        panic!("missing rational reduction");
    };
    assert!(matches!(proof.answer, Answer::NoSolution { .. }));
    assert!(!proof.domain.constraints.is_empty());
}

#[test]
fn reduced_roots_cannot_be_omitted_or_replaced_by_a_different_problem() {
    for input in [CIRCLE, "{system({x*y=6},{x^2+y^2=13})}"] {
        let original = solve_ok(input);
        let mut missing = original.clone();
        missing.steps[1].detail = None;
        assert!(!verify(&missing).passed(), "missing proof: {input}");

        let other = solve_ok("{system({x+y=7},{x*y=12})}");
        let mut renamed = original;
        renamed.steps[1].detail.clone_from(&other.steps[1].detail);
        renamed.steps[1].rule = math_core::RuleId::new("sys_nonlinear_subst");
        assert!(!verify(&renamed).passed(), "renamed proof: {input}");
    }
}

#[test]
fn symmetric_sum_product_uses_vieta_and_orders_both_pairs() {
    let mut solution = solve_ok("{system({=({x+y},{5})},{=({x*y},{6})})}");
    assert_pairs(&solution, &[(2, 3), (3, 2)]);
    let Some(StepDetail::Calculations(rows)) = &mut solution.steps[2].detail else {
        panic!("missing partner");
    };
    assert_eq!(rows[1].chain, vec![expression("{5-2}"), Expr::int(3)]);
    rows[1].chain[0] = expression("{6-3}");
    assert!(!verify(&solution).passed());
}

#[test]
fn symmetric_circle_product_yields_four_sign_pairs() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x*y},{12})})}");
    assert_pairs(&solution, &[(-4, -3), (-3, -4), (3, 4), (4, 3)]);
    let Some(StepDetail::SubProof(proof)) = &solution.steps[1].detail else {
        panic!("missing branches")
    };
    let Answer::RootSet { roots, .. } = &proof.answer else {
        panic!("missing roots")
    };
    assert_eq!(roots.len(), 4, "both sums +7 and -7 must contribute");
    let mut forged = solution.clone();
    let Some(StepDetail::Calculations(rows)) = &mut forged.steps[0].detail else {
        panic!("missing square of sum")
    };
    rows[0].chain = vec![Expr::int(25), Expr::int(25)];
    assert!(!verify(&forged).passed());
    let mut missing = solution;
    let Answer::SolutionTuples { tuples, .. } = &mut missing.answer else {
        panic!("missing pairs")
    };
    tuples.truncate(2);
    let Some(StepDetail::Calculations(rows)) = &mut missing.steps[2].detail else {
        panic!("missing coordinates")
    };
    rows.truncate(4);
    assert!(!verify(&missing).passed());
}

#[test]
fn sum_and_difference_signs_coalesce_only_at_zero() {
    for (input, pairs) in [
        ("{system({x*y=-4},{x^2+y^2=8})}", vec![(-2, 2), (2, -2)]),
        ("{system({x*y=4},{x^2+y^2=8})}", vec![(-2, -2), (2, 2)]),
        (
            "{system({x*y=0},{x^2+y^2=9})}",
            vec![(-3, 0), (0, -3), (0, 3), (3, 0)],
        ),
        ("{system({x*y=0},{x^2+y^2=0})}", vec![(0, 0)]),
    ] {
        assert_pairs(&solve_ok(input), &pairs);
    }
    let impossible = solve_ok("{system({x*y=4},{x^2+y^2=1})}");
    assert!(matches!(impossible.answer, Answer::NoSolution { .. }));
}

#[test]
fn fractional_system_clears_denominators_with_guards() {
    let solution =
        solve_ok("{system({=({frac({1},{x})+frac({1},{y})},{frac({5},{6})})},{=({x+y},{5})})}");
    assert_pairs(&solution, &[(2, 3), (3, 2)]);
    assert!(solution.domain.constraints.iter().any(
        |guard| matches!(guard, math_core::ast::Constraint::NonZero(expr)
                if expr.free_symbols().contains(&SymbolId::new("y")))
    ));
}

#[test]
fn difference_of_squares_reduces_through_the_linear_member() {
    let solution = solve_ok("{system({=({x^2-y^2},{5})},{=({x-y},{1})})}");
    assert_pairs(&solution, &[(3, 2)]);
}

#[test]
fn identical_quadratic_parts_are_subtracted() {
    let mut solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x^2+y^2+2x},{24})})}");
    let (x, _) = pair(&tuples(&solution)[0], "x", "y");
    assert_eq!(x.to_string(), "-1/2");
    assert_eq!(tuples(&solution).len(), 2);
    let Some(StepDetail::Calculations(rows)) = &solution.steps[0].detail else {
        panic!("missing elimination");
    };
    assert_eq!(rows[0].chain, vec![x]);
    let Answer::SolutionTuples { tuples, .. } = &mut solution.answer else {
        unreachable!()
    };
    tuples.pop();
    let Some(StepDetail::Calculations(rows)) = &mut solution.steps[2].detail else {
        unreachable!()
    };
    rows.truncate(2);
    assert!(!verify(&solution).passed());
}

#[test]
fn irrational_quadratic_surd_tuples_verify() {
    let solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{3})})}");
    assert_eq!(tuples(&solution).len(), 2);
    assert!(tuples(&solution).iter().any(|tuple| {
        tuple
            .values()
            .any(|value| value.to_string().contains("sqrt"))
    }));
}

#[test]
fn circle_and_line_without_real_tuple_returns_no_solution() {
    let solution = solve_ok("{system({=({x^2+y^2},{4})},{=({x+y},{10})})}");
    assert!(matches!(
        solution.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real
        }
    ));
}

#[test]
fn three_by_three_linear_plus_quadratic_is_solved() {
    let solution = solve_ok("{system({=({x+y+z},{6})},{=({y-z},{0})},{=({x^2+y^2+z^2},{14})})}");
    assert_eq!(tuples(&solution).len(), 2);
    assert!(tuples(&solution).iter().all(|tuple| tuple.len() == 3));
}

#[test]
fn tuples_are_complete_and_bind_every_unknown() {
    let solution = solve_ok("{system({=({x+y},{5})},{=({x*y},{6})})}");
    let Answer::SolutionTuples { vars, tuples, .. } = &solution.answer else {
        panic!("expected tuples");
    };
    assert_eq!(vars, &vec![SymbolId::new("x"), SymbolId::new("y")]);
    assert!(
        tuples
            .iter()
            .all(|tuple| tuple.len() == vars.len() && vars.iter().all(|v| tuple.contains_key(v)))
    );
}

#[test]
fn verifier_rejects_a_corrupted_tuple() {
    let mut solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x+y},{7})})}");
    let Answer::SolutionTuples {
        tuples,
        completeness,
        ..
    } = &mut solution.answer
    else {
        panic!("expected tuples");
    };
    let first = tuples.first_mut().expect("tuple");
    first.insert(SymbolId::new("y"), Expr::int(5));
    *completeness = Completeness::Complete;
    let report = verify(&solution);
    assert!(!report.passed());
    assert!(
        report
            .step_reports
            .iter()
            .any(|step| step.failure == Some(VerifyFailure::NonlinearTupleMismatch)),
        "{report:?}"
    );
}

#[test]
fn verifier_rejects_a_duplicate_tuple() {
    let mut solution = solve_ok("{system({=({x+y},{5})},{=({x*y},{6})})}");
    let Answer::SolutionTuples { tuples, .. } = &mut solution.answer else {
        panic!("expected tuples");
    };
    let duplicate = tuples[0].clone();
    tuples.push(duplicate);
    assert!(!verify(&solution).passed());
}

#[test]
fn verifier_rejects_forged_no_solution_on_solvable_quadratic_system() {
    let mut solution = solve_ok("{system({=({x^2+y^2},{25})},{=({x*y},{12})})}");
    solution.answer = Answer::NoSolution {
        base_set: math_core::ast::BaseSet::Real,
    };
    assert!(!verify(&solution).passed());
}

#[test]
fn disjoint_parabolas_prove_no_real_solution() {
    let solution = solve_ok("{system({=({y},{x^2+2*x+4})},{=({y},{-x^2-3*x})})}");
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real,
        }
    );
    assert!(verify(&solution).passed());
}

#[test]
fn squared_factor_keeps_the_zero_branch() {
    let solution = solve_ok("{system({x^2*y=0},{x+y=2})}");
    assert_pairs(&solution, &[(0, 2), (2, 0)]);
    let solution = solve_ok("{system({x^2*y=0},{x^2+y=1})}");
    assert_pairs(&solution, &[(-1, 0), (0, 1), (1, 0)]);
}

#[test]
fn symbolic_vieta_requires_the_actual_pair_and_both_calculations() {
    let solution = solve_ok("{system({x+y=a+b},{x*y=a*b})}");
    assert_eq!(solution.steps.len(), 1);
    assert_eq!(tuples(&solution).len(), 2);
    for mode in ["detail", "sum", "product", "after", "extra", "swap", "rule"] {
        let mut bad = solution.clone();
        let step = &mut bad.steps[0];
        let Some(StepDetail::Calculations(rows)) = &mut step.detail else {
            unreachable!()
        };
        match mode {
            "detail" => step.detail = None,
            "sum" => rows[0].lhs = Some(expression("{a+b+1}")),
            "product" => rows[1].chain[0] = expression("{a+b}"),
            "after" => step.after = Expr::int(0),
            "rule" => step.rule = math_core::RuleId::new("system_nonlinear_back_sub"),
            _ => {
                let Answer::SolutionTuples { tuples, .. } = &mut bad.answer else {
                    unreachable!()
                };
                if mode == "extra" {
                    tuples[0].insert(SymbolId::new("z"), Expr::int(1));
                } else {
                    tuples.swap(0, 1);
                }
            }
        }
        assert!(!verify(&bad).passed(), "{mode}");
    }

    let mut repeated = solve_ok("{system({x+y=2*a},{x*y=a^2})}");
    let Answer::SolutionTuples { tuples, .. } = &mut repeated.answer else {
        unreachable!()
    };
    assert_eq!(tuples.len(), 1);
    tuples.push(tuples[0].clone());
    assert!(!verify(&repeated).passed());
}

#[path = "nonlinear_systems/directions.rs"]
mod directions;

#[path = "nonlinear_systems/plane.rs"]
mod plane;

#[path = "nonlinear_systems/coordinates.rs"]
mod coordinates;
