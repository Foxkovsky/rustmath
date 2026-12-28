//! Exact regular and exceptional fibers of rectangular systems.
use super::rank::freedom;
use super::*;

fn analyze(input: &str, vars: &[&str], probes: &[(i64, i64, Option<usize>)]) -> Solution {
    let solution = solve_system(input, vars);
    assert_eq!(solution.method, MethodId::SystemParametric);
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.domain.constraints.is_empty());
    assert!(verify(&solution).passed(), "{input}");
    for &(n, d, dimension) in probes {
        let t = Rat::new(Int::from_i64(n), Int::from_i64(d)).unwrap();
        let binding = BTreeMap::from([(SymbolId::new("a"), t)]);
        let branch = matching(branches(&solution), &binding);
        assert_eq!(freedom(branch), dimension, "{input} at {n}/{d}");
        assert_branch_matches_numeric(branch, &expr(input), &binding, vars);
    }
    solution
}

#[test]
fn the_full_column_rank_case_has_a_singular_inconsistent_fiber() {
    let q = analyze(
        "{system({a*x+y=1},{2*a*x+2*y=2},{x+y=3})}",
        &["x", "y"],
        &[(-1, 1, Some(0)), (1, 1, None), (3, 2, Some(0))],
    );
    assert_eq!(branches(&q).len(), 2);
}

#[test]
fn a_residual_can_select_a_single_consistent_parameter() {
    let solution = analyze(
        "{system({a*x+y=1},{x+y=3},{x-y=0})}",
        &["x", "y"],
        &[(-1, 3, Some(0)), (-1, 1, None), (1, 1, None), (3, 2, None)],
    );
    for mode in 0..3 {
        let mut bad = solution.clone();
        let Answer::Conditional { branches } = &mut bad.answer else {
            panic!("missing partition")
        };
        let consistent = branches.iter().position(|b| freedom(b).is_some()).unwrap();
        if mode == 0 {
            branches.remove(consistent);
        } else if mode == 1 {
            let reference = branches
                .iter()
                .find(|b| freedom(b).is_none())
                .unwrap()
                .steps[0]
                .clone();
            let b = &mut branches[consistent];
            *b.answer = Answer::NoSolution {
                base_set: math_core::BaseSet::Real,
            };
            b.steps[0].after = b.steps[0].before.clone();
            b.steps[0].obligation = Obligation::NoSolutionProof;
            b.steps[0].rule = reference.rule;
            b.steps[0].kind = reference.kind;
        } else {
            let Answer::SystemSolution { assignments, .. } = branches[consistent].answer.as_mut()
            else {
                panic!("missing assignment")
            };
            assignments.insert(SymbolId::new("x"), Expr::int(9));
        }
        assert!(!verify(&bad).passed());
    }
}

#[test]
fn a_wide_system_gains_a_second_free_variable_at_the_drop() {
    let solution = analyze(
        "{system({a*x+y+z=1},{x+y+z=1})}",
        &["x", "y", "z"],
        &[(-1, 1, Some(1)), (1, 1, Some(2)), (3, 2, Some(1))],
    );
    assert_eq!(branches(&solution).len(), 2);
}

#[test]
fn rank_one_with_nonconstant_coefficients_can_have_just_one_plane() {
    analyze(
        "{system({a*x+y+z=1},{2*a*x+2*y+2*z=2},{a*x+y+z=a})}",
        &["x", "y", "z"],
        &[(-1, 1, None), (0, 1, None), (1, 1, Some(2)), (3, 2, None)],
    );
}

#[test]
fn a_generic_solution_can_be_uniform_with_extra_rows_or_columns() {
    for (input, vars, dimension) in [
        ("{system({x+y=1},{x-y=a},{2*x=a+1})}", &["x", "y"][..], 0),
        ("{system({x+a*y+z=1},{y+z=2})}", &["x", "y", "z"][..], 1),
        ("{system({x+a*y=1},{2*x+2*a*y=2})}", &["x", "y"][..], 1),
    ] {
        let q = solve_system(input, vars);
        assert!(verify(&q).passed());
        assert!(
            matches!(q.answer,Answer::SystemSolution{free_vars,completeness:Completeness::Complete,..} if free_vars.len()==dimension)
        );
    }
}
