//! Signed monomial changes, their original poles and all real lifts.
use super::*;

#[test]
fn conjugate_atom_values_lift_in_both_orders_and_all_signs() {
    let solution = solve_ok("{system({x^8+y^4=103682},{x^8*y^4=1})}");
    assert_eq!(tuples(&solution).len(), 8);
    let Some(StepDetail::SubProof(proof)) = &solution.steps[1].detail else {
        panic!("missing reduced system");
    };
    assert!(matches!(proof.problem, Expr::System(_)));
    let mut missing = solution.clone();
    let Answer::SolutionTuples { tuples, .. } = &mut missing.answer else {
        unreachable!()
    };
    tuples.pop();
    let Some(StepDetail::Calculations(rows)) = &mut missing.steps[2].detail else {
        unreachable!()
    };
    rows.truncate(14);
    assert!(!verify(&missing).passed());

    let mut duplicate = solution;
    let Answer::SolutionTuples { tuples, .. } = &mut duplicate.answer else {
        unreachable!()
    };
    tuples[1] = tuples[0].clone();
    let Some(StepDetail::Calculations(rows)) = &mut duplicate.steps[2].detail else {
        unreachable!()
    };
    rows[2] = rows[0].clone();
    rows[3] = rows[1].clone();
    assert!(!verify(&duplicate).passed());
}

#[test]
fn odd_powers_of_two_conjugates_keep_both_real_tuples() {
    let solution = solve_ok("{system({x^3+y^3=14},{x^3*y^3=-1})}");
    assert_eq!(tuples(&solution).len(), 2);
    let mut forged = solution;
    forged.answer = Answer::NoSolution {
        base_set: math_core::ast::BaseSet::Real,
    };
    forged.steps.pop();
    assert!(!verify(&forged).passed());
}

#[test]
fn a_mixed_laurent_pair_keeps_its_pole_and_both_reciprocal_levels() {
    let mut solution = solve_ok(
        "{system({128*(x^7+frac({1},{x^7}))+y^5=16417},{128*(x^7+frac({1},{x^7}))-y^5=16353})}",
    );
    let values = tuples(&solution)
        .iter()
        .map(|t| {
            let (x, y) = pair(t, "x", "y");
            assert_eq!(y, Expr::int(2));
            x.to_string()
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(values, ["1/2".to_owned(), "2".to_owned()].into());
    assert!(!solution.domain.constraints.is_empty());
    solution.domain.constraints.clear();
    assert!(!verify(&solution).passed());
}

#[test]
fn clearing_coordinates_does_not_remove_admissible_zero_or_restore_a_pole() {
    let s = solve_ok("{system({x^6+y^5=1},{2x^6-y^5=-1})}");
    assert_pairs(&s, &[(0, 1)]);
    for input in [
        "{system({frac({1},{x^6})+y^5=1},{2frac({1},{x^6})-y^5=-1})}",
        "{system({x^6+y^5=0},{2x^6-y^5=-3})}",
    ] {
        assert!(matches!(solve_ok(input).answer, Answer::NoSolution { .. }));
    }
}

#[test]
fn a_rational_coordinate_cannot_assume_a_new_pole_or_change_coefficients() {
    // All points over the forbidden axis were dropped in the proof.
    // Reusing its reduced system on the full plane must fail.
    let mut s = solve_ok("{system({frac({1},{x^6})+y^5=1},{2frac({1},{x^6})-y^5=-1})}");
    assert!(matches!(s.answer, Answer::NoSolution { .. }));
    s.problem = expression("{system({x^6+y^5=1},{2x^6-y^5=-1})}");
    s.steps[0].before = s.problem.clone();
    s.domain.constraints.clear();
    assert!(!verify(&s).passed());

    let mut empty = solve_ok("{system({x^6+y^5=0},{2x^6-y^5=-3})}");
    assert!(matches!(empty.answer, Answer::NoSolution { .. }));
    empty.problem = expression("{system({x^6+y^5=0},{2x^6-y^5=3})}");
    empty.steps[0].before = empty.problem.clone();
    assert!(!verify(&empty).passed());
}

#[test]
fn unsupported_irrational_lift_is_never_an_empty_fiber_certificate() {
    let source = expression("{system({x^2+y=0},{x^2*y=-2})}");
    // One of the two images is (sqrt(2), -sqrt(2)), with two fourth roots.
    if let Ok(s) = solve(&source, &Opts::default()) {
        assert!(!matches!(s.answer, Answer::NoSolution { .. }) || !verify(&s).passed());
    }
}
