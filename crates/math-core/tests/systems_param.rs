//! End-to-end coverage for single-parameter 2x2 and 3x3 linear systems (M2-13b).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
#[path = "support/branch_witness.rs"]
mod branch_witness;
#[path = "support/system_witness.rs"]
mod system_witness;
use branch_witness::{branches, expr, matching, rat_expr, substitute, values};
use math_core::ast::{
    Answer, Completeness, ConditionalBranch, Confidence, Constraint, Expr, Guard, MethodId,
    Obligation, Opts, RelOp, Solution, SymbolId,
};
use math_core::num::{Int, Rat};
use math_core::poly::multivar::MultiPoly;
use math_core::{canon, solve, verify};
use std::collections::BTreeMap;
use system_witness::{assert_branch_matches_numeric, opts, solve_system, substituted_assignments};
const FLAGSHIP: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}";
const DET_A2_PLUS_1: &str = "{system({=({a*x-y},{1})},{=({x+a*y},{1})})}";
const DET_IRRATIONAL: &str = "{system({=({a*x+y},{1})},{=({2x+a*y},{1})})}";
#[test]
fn flagship_has_three_branches() {
    assert_eq!(branches(&solve_system(FLAGSHIP, &["x", "y"])).len(), 3);
}
#[test]
fn flagship_verifies() {
    assert!(verify(&solve_system(FLAGSHIP, &["x", "y"])).passed());
}
#[test]
fn flagship_reports_three_proved_branches() {
    let report = verify(&solve_system(FLAGSHIP, &["x", "y"]));
    assert_eq!(report.branch_reports.len(), 3);
    assert!(report.branch_reports.iter().all(|branch| branch.passed()));
}
#[test]
fn flagship_confidence_proved() {
    assert_eq!(
        solve_system(FLAGSHIP, &["x", "y"]).confidence,
        Confidence::Proved
    );
}
#[test]
fn flagship_method_is_system_parametric() {
    assert_eq!(
        solve_system(FLAGSHIP, &["x", "y"]).method,
        MethodId::SystemParametric
    );
}
#[test]
fn flagship_condition_shape() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let ops = branches(&solution)
        .iter()
        .flat_map(|branch| branch.condition.guards().iter().map(Guard::op))
        .collect::<Vec<_>>();
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Eq).count(), 2);
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Neq).count(), 2);
}
#[test]
fn flagship_top_step_is_case_split() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    assert_eq!(
        solution.steps.last().map(|step| &step.obligation),
        Some(&Obligation::ParametricCaseSplit)
    );
}
#[test]
fn flagship_at_one_is_library() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    assert_eq!(
        substituted_assignments(branch, &values(&[("a", 1)]))
            .get(&SymbolId::new("x"))
            .cloned(),
        Some(canon(&expr("{1-y}")).unwrap())
    );
}
#[test]
fn flagship_at_one_free_vars() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
}
#[test]
fn flagship_at_minus_one_no_solution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", -1)]));
    assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
}
#[test]
fn flagship_at_zero_is_unit_solution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let bindings = values(&[("a", 0)]);
    let assignments = substituted_assignments(matching(branches(&solution), &bindings), &bindings);
    assert_eq!(assignments.get(&SymbolId::new("x")), Some(&Expr::int(1)));
    assert_eq!(assignments.get(&SymbolId::new("y")), Some(&Expr::int(1)));
}
#[test]
fn flagship_at_two_is_third_solution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let bindings = values(&[("a", 2)]);
    let assignments = substituted_assignments(matching(branches(&solution), &bindings), &bindings);
    let third = canon(&rat_expr(&Rat::new(Int::one(), Int::from_i64(3)).unwrap())).unwrap();
    assert_eq!(assignments.get(&SymbolId::new("x")), Some(&third));
}
#[test]
fn flagship_witnesses_select_one_branch() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    for a in [1, -1, 0, 2] {
        let _ = matching(branches(&solution), &values(&[("a", a)]));
    }
}
#[test]
fn flagship_witness_answers_match_numeric() {
    let problem = expr(FLAGSHIP);
    // Compare solutions, not proof syntax. The inferred and explicit routes
    // use different elimination steps, including at the two singularities.
    for options in [Opts::default(), opts(&["x", "y"])] {
        let solution = solve(&problem, &options).unwrap();
        assert!(verify(&solution).passed());
        assert_eq!(solution.method, MethodId::SystemParametric);
        assert_eq!(
            solution.target_vars,
            [SymbolId::new("x"), SymbolId::new("y")]
        );
        assert_eq!(branches(&solution).len(), 3);
        for a in -3..=3 {
            let bindings = values(&[("a", a)]);
            assert_branch_matches_numeric(
                matching(branches(&solution), &bindings),
                &problem,
                &bindings,
                &["x", "y"],
            );
        }
    }
}
#[test]
fn flagship_branch_domains_match_condition() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    for branch in branches(&solution) {
        for guard in branch.condition.guards() {
            let constraint = match guard.op() {
                RelOp::Eq => Constraint::zero(guard.lhs().clone()),
                _ => Constraint::non_zero(guard.lhs().clone()),
            };
            assert!(branch.domain.constraints.contains(&constraint));
        }
    }
}
#[test]
fn flagship_generic_has_two_guards() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    assert!(
        branches(&solution)
            .iter()
            .any(|branch| branch.condition.guards().len() == 2)
    );
}
#[test]
fn flagship_exceptional_branch_step_is_system_substitution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    assert_eq!(
        branch.steps.last().map(|step| &step.obligation),
        Some(&Obligation::SystemSubstitution)
    );
}
#[test]
fn flagship_no_solution_branch_step_is_no_solution_proof() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", -1)]));
    assert_eq!(
        branch.steps.last().map(|step| &step.obligation),
        Some(&Obligation::NoSolutionProof)
    );
}
#[test]
fn det_a2_plus_1_is_bare_system_solution() {
    let solution = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert!(matches!(solution.answer, Answer::SystemSolution { .. }));
}
#[test]
fn det_a2_plus_1_verifies() {
    let solution = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert!(verify(&solution).passed());
    assert_eq!(solution.confidence, Confidence::Proved);
}
#[test]
fn det_a2_plus_1_has_system_substitution_step() {
    let solution = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert_eq!(
        solution.steps.last().map(|step| &step.obligation),
        Some(&Obligation::SystemSubstitution)
    );
}
#[test]
fn det_a2_plus_1_instantiations_match_numeric() {
    let problem = expr(DET_A2_PLUS_1);
    for a in [-2, -1, 0, 1, 2] {
        let bindings = values(&[("a", a)]);
        let numeric = solve(&substitute(&problem, &bindings), &opts(&["x", "y"])).unwrap();
        assert!(verify(&numeric).passed());
        assert!(matches!(numeric.answer, Answer::SystemSolution { .. }));
    }
}
#[test]
fn irrational_singularities_and_regular_solution_are_exact() {
    use math_core::poly::rational::extract_multivar_rational;
    let solution = solve_system(DET_IRRATIONAL, &["x", "y"]);
    assert!(verify(&solution).passed());
    assert_eq!(solution.confidence, Confidence::Proved);
    let branches = branches(&solution);
    assert_eq!(branches.len(), 2);

    let poly = |s| MultiPoly::from_expr(&expr(s)).unwrap().unwrap();
    let det = poly("{a^2-2}");
    for branch in branches {
        let guards = branch.condition.guards();
        assert_eq!(guards.len(), 1);
        let guard = guards.first().unwrap();
        assert_eq!(
            MultiPoly::from_expr(guard.lhs()).unwrap().as_ref(),
            Some(&det)
        );
    }
    let branch = |op| {
        branches
            .iter()
            .find(|b| b.condition.guards().first().unwrap().op() == op)
            .unwrap()
    };
    // At either root of a² = 2, the second left side is a times the
    // first, but the right sides would then require a = 1.
    assert!(matches!(
        &*branch(RelOp::Eq).answer,
        Answer::NoSolution { .. }
    ));
    let Answer::SystemSolution {
        assignments,
        free_vars,
        completeness: Completeness::Complete,
        ..
    } = &*branch(RelOp::Neq).answer
    else {
        panic!("expected a complete regular solution");
    };
    assert!(free_vars.is_empty());
    assert_eq!(assignments.len(), 2);
    for (name, expected) in [("x", "{a-1}"), ("y", "{a-2}")] {
        let (num, den) = extract_multivar_rational(&assignments[&SymbolId::new(name)])
            .unwrap()
            .unwrap();
        assert_eq!(
            num.checked_mul(&det).unwrap(),
            poly(expected).checked_mul(&den).unwrap()
        );
    }
}

#[test]
fn irrational_system_rejects_a_wrong_assignment_or_omitted_singularities() {
    let solution = solve_system(DET_IRRATIONAL, &["x", "y"]);
    let mut missing = solution.clone();
    let Answer::Conditional { branches } = &mut missing.answer else {
        unreachable!()
    };
    branches.retain(|b| !matches!(&*b.answer, Answer::NoSolution { .. }));
    assert_eq!(branches.len(), 1);
    assert!(!verify(&missing).passed());

    let mut changed = solution;
    let Answer::Conditional { branches } = &mut changed.answer else {
        unreachable!()
    };
    for branch in branches {
        if let Answer::SystemSolution { assignments, .. } = &mut *branch.answer {
            assignments.insert(SymbolId::new("x"), Expr::int(0));
        }
    }
    assert!(!verify(&changed).passed());
}

#[path = "systems_param/rank.rs"]
mod rank;

#[path = "systems_param/reciprocal.rs"]
mod reciprocal;

#[path = "systems_param/trace.rs"]
mod trace;

#[path = "systems_param/shifted.rs"]
mod shifted;

#[path = "systems_param/rectangular.rs"]
mod rectangular;

#[path = "systems_param/algebraic.rs"]
mod algebraic;
