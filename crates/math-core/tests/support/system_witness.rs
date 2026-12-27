//! Compare the symbolic branch for a parameter witness with the instantiated system.
use super::branch_witness::{expr, substitute};
use math_core::ast::{Answer, ConditionalBranch, Expr, Opts, Solution, SymbolId};
use math_core::num::Rat;
use math_core::{canon, solve, verify};
use std::collections::BTreeMap;

pub(super) fn opts(vars: &[&str]) -> Opts {
    Opts::default().with_system_vars(vars.iter().map(|name| SymbolId::new(*name)).collect())
}

pub(super) fn solve_system(input: &str, vars: &[&str]) -> Solution {
    solve(&expr(input), &opts(vars)).unwrap()
}

pub(super) fn substituted_assignments(
    branch: &ConditionalBranch,
    bindings: &BTreeMap<SymbolId, Rat>,
) -> BTreeMap<SymbolId, Expr> {
    let Answer::SystemSolution { assignments, .. } = &*branch.answer else {
        panic!("expected system solution, got {:?}", branch.answer);
    };
    assignments
        .iter()
        .map(|(var, value)| (var.clone(), canon(&substitute(value, bindings)).unwrap()))
        .collect()
}

pub(super) fn assert_branch_matches_numeric(
    branch: &ConditionalBranch,
    problem: &Expr,
    bindings: &BTreeMap<SymbolId, Rat>,
    vars: &[&str],
) {
    let numeric = solve(&substitute(problem, bindings), &opts(vars)).unwrap();
    assert!(verify(&numeric).passed());
    match (&*branch.answer, &numeric.answer) {
        (
            Answer::SystemSolution {
                free_vars: left_free,
                ..
            },
            Answer::SystemSolution {
                free_vars: right_free,
                assignments: right_assignments,
                ..
            },
        ) => {
            assert_eq!(left_free, right_free);
            assert_eq!(
                &substituted_assignments(branch, bindings),
                right_assignments
            );
        }
        (Answer::NoSolution { .. }, Answer::NoSolution { .. }) => {}
        (left, right) => panic!("branch answer {left:?} disagrees with numeric {right:?}"),
    }
}
