//! Rank changes and consistency on non-rational parameter loci.
use super::rank::freedom;
use super::*;

fn dimension(s: &Solution, equation: Option<&str>) -> Option<usize> {
    let factor = equation.map(|p| MultiPoly::from_expr(&expr(p)).unwrap().unwrap());
    let mut matching = branches(s).iter().filter(|b| {
        let guards = b.condition.guards();
        if let Some(p) = &factor {
            guards.len() == 1
                && guards.iter().any(|g| {
                    g.op() == RelOp::Eq
                        && MultiPoly::from_expr(g.lhs()).unwrap().as_ref() == Some(p)
                })
        } else {
            guards.iter().all(|g| g.op() == RelOp::Neq)
        }
    });
    let dim = freedom(matching.next().unwrap());
    assert!(matching.next().is_none());
    dim
}

#[test]
fn square_and_implicit_systems_share_the_regular_and_singular_fibers() {
    let three = solve_system(
        "{system({a*x+y+z=1},{2*x+a*y+z=1},{z=0})}",
        &["x", "y", "z"],
    );
    let implicit = solve(&expr(DET_IRRATIONAL), &Opts::default()).unwrap();
    for s in [three, implicit] {
        assert_eq!(s.method, MethodId::SystemParametric);
        assert!(verify(&s).passed());
        assert_eq!(branches(&s).len(), 2);
        assert_eq!(dimension(&s, None), Some(0));
        assert_eq!(dimension(&s, Some("{a^2-2}")), None);
    }
}

#[test]
fn rectangular_solution_survives_a_singular_choice_of_columns() {
    let s = solve_system("{system({a*x+y+z=1},{x+(a+1)*y+z=1})}", &["x", "y", "z"]);
    assert!(verify(&s).passed());
    assert!(branches(&s).iter().all(|b| freedom(b) == Some(1)));
}

#[test]
fn consistency_distinguishes_coprime_components_of_a_reducible_determinant() {
    let mut s = solve_system(
        "{system({x+y=a},{(a^2-2)*(a^3-2)*(x-y)=a^2-2})}",
        &["x", "y"],
    );
    assert!(verify(&s).passed());
    assert_eq!(branches(&s).len(), 3);
    assert_eq!(dimension(&s, None), Some(0));
    assert_eq!(dimension(&s, Some("{a^2-2}")), Some(1));
    assert_eq!(dimension(&s, Some("{a^3-2}")), None);
    let Answer::Conditional { branches } = &mut s.answer else {
        unreachable!()
    };
    let k = branches.iter().position(|b| freedom(b) == Some(1)).unwrap();
    let j = branches.iter().position(|b| freedom(b).is_none()).unwrap();
    branches[k].answer = branches[j].answer.clone();
    branches[k].steps = branches[j].steps.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn inverse_of_a_polynomial_on_a_quadratic_component_is_rechecked() {
    let mut s = solve_system("{system({(a^2-2)*(x+y)=0},{(a+1)*(x-y)=1})}", &["x", "y"]);
    assert!(verify(&s).passed());
    assert_eq!(dimension(&s, Some("{a^2-2}")), Some(1));
    assert_eq!(dimension(&s, Some("{a+1}")), None);
    let Answer::Conditional { branches } = &mut s.answer else {
        unreachable!()
    };
    let b = branches.iter_mut().find(|b| freedom(b) == Some(1)).unwrap();
    let Answer::SystemSolution { assignments, .. } = b.answer.as_mut() else {
        unreachable!()
    };
    let value = assignments.values_mut().next().unwrap();
    *value = Expr::add(vec![value.clone(), Expr::int(2)]);
    assert!(!verify(&s).passed());
}

#[test]
fn a_consistency_condition_can_have_only_irrational_witnesses() {
    let s = solve_system("{system({x+y=1},{x-y=1},{a*x+y=a^2+a-2})}", &["x", "y"]);
    assert!(verify(&s).passed());
    assert_eq!(dimension(&s, None), None);
    assert_eq!(dimension(&s, Some("{a^2-2}")), Some(0));
}
