//! Exact finite fibers, degree loss, and original denominator restrictions.
use super::{Answer, StepDetail, assert_pairs, pair, solve_ok, tuples, verify};
use math_core::{ast::BaseSet, canon::QuadSurd, num::Rat};

#[test]
fn degree_loss_can_either_remove_a_direction_or_leave_a_point() {
    // At x=0 both leading coefficients vanish. The first pair
    // becomes inconsistent. The second keeps the equation y=3.
    let s = solve_ok("{system({x^2*y+x^6=65},{3*x^2*y-x^6=-61})}");
    // x^6=64, x^2*y=1.
    for t in tuples(&s) {
        let (x, y) = pair(t, "x", "y");
        assert_eq!(
            QuadSurd::try_from_expr(&x)
                .unwrap()
                .unwrap()
                .checked_pow(2)
                .unwrap(),
            QuadSurd::from_rat(&Rat::from_i64(4))
        );
        assert_eq!(
            QuadSurd::try_from_expr(&y)
                .unwrap()
                .unwrap()
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(4)))
                .unwrap(),
            QuadSurd::from_rat(&Rat::one())
        );
    }
    assert_eq!(tuples(&s).len(), 2);
    let s = solve_ok("{system({x*y^5+y+x^4=3},{x*y^5+y-x^4=3})}");
    assert_pairs(&s, &[(0, 3)]);
}

#[test]
fn repeated_factors_do_not_duplicate_a_finite_grid() {
    // Clearing the invertible combination leaves the two axis polynomials.
    let s = solve_ok("{system({(x-1)^5*(x+2)+(y-3)^4*(y+4)=0},{3*(x-1)^5*(x+2)-(y-3)^4*(y+4)=0})}");
    assert_pairs(&s, &[(-2, -4), (-2, 3), (1, -4), (1, 3)]);
}

#[test]
fn independent_quadratic_fields_do_not_need_a_shared_radical() {
    let mut s = solve_ok("{system({x^2-2+(y-x-1)^2*(y^2-3)=0},{3*(x^2-2)-(y-x-1)^2*(y^2-3)=0})}");
    assert_eq!(tuples(&s).len(), 6);
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let three = QuadSurd::from_rat(&Rat::from_i64(3));
    let mut separate = 0;
    for t in tuples(&s) {
        let (x, y) = pair(t, "x", "y");
        let x = QuadSurd::try_from_expr(&x).unwrap().unwrap();
        let y = QuadSurd::try_from_expr(&y).unwrap().unwrap();
        assert_eq!(x.checked_pow(2).unwrap(), two);
        if y.checked_pow(2).unwrap() == three {
            separate += 1;
        } else {
            assert_eq!(y.checked_sub(&x).unwrap(), QuadSurd::from_rat(&Rat::one()));
        }
    }
    assert_eq!(separate, 4);
    let Answer::SolutionTuples { tuples, .. } = &mut s.answer else {
        panic!("expected grid")
    };
    tuples.pop();
    let Some(StepDetail::Calculations(v)) = &mut s.steps[2].detail else {
        panic!("work")
    };
    v.pop();
    assert!(!verify(&s).passed());
}

#[test]
fn there_can_be_no_finite_projection_even_with_a_nonconstant_resultant() {
    let s = solve_ok("{system({x^2*y+1=0},{x^2*y+1+x^3=0})}");
    assert!(matches!(
        s.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
}

#[test]
fn poles_are_removed_before_counting_repeated_real_roots() {
    let s = solve_ok(
        "{system({frac({(x-1)*((x-1)*(x+2)+(y-3)*(y+4))},{x-1})=0},{3*(x-1)*(x+2)-(y-3)*(y+4)=0})}",
    );
    assert_pairs(&s, &[(-2, -4), (-2, 3)]);
}

#[test]
fn the_degree_drop_cannot_be_removed_with_the_common_leading_coefficient() {
    // At x=0 both polynomials reduce to y-3. The solution cannot
    // be discarded along with the projective points at infinity.
    let mut s = solve_ok("{system({x*y^5+y+x^4=3},{x*y^5+y-x^4=3})}");
    let other = solve_ok("{system({y^6=1},{x*y^5=0})}");
    assert_eq!(s.steps[0].rule.as_str(), "kernel_eliminate_variable");
    s.steps.truncate(2);
    s.steps[0].after = other.steps[0].after.clone();
    let args = s.steps[1].args.clone();
    s.steps[1] = other.steps[1].clone();
    s.steps[1].args = args;
    s.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(!verify(&s).passed());
}

#[test]
fn an_irrational_leading_locus_can_disappear_or_retain_real_points() {
    let empty = solve_ok("{system({(x^3-2)*y^2+1=0},{(x^3-2)*y^2+x^3-1=0})}");
    assert!(matches!(
        empty.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
    let s = solve_ok("{system({(x^2-2)*y^3+x*y=2},{(x^2-2)*y^3+x*y+x^2=4})}");
    assert_eq!(tuples(&s).len(), 2);
    for t in tuples(&s) {
        let (x, y) = pair(t, "x", "y");
        assert_eq!(x, y);
        assert_eq!(
            QuadSurd::try_from_expr(&x)
                .unwrap()
                .unwrap()
                .checked_pow(2)
                .unwrap(),
            QuadSurd::from_rat(&Rat::from_i64(2))
        );
    }
}

#[test]
fn a_common_vertical_line_is_not_an_empty_finite_fiber() {
    let input = super::expression("{system({(x-1)*(y^3+x^2)=0},{(x-1)*(y^3+x^2+1)=0})}");
    if let Ok(s) = super::solve(&input, &super::Opts::new()) {
        assert!(
            !matches!(
                s.answer,
                Answer::NoSolution { .. } | Answer::SolutionTuples { .. }
            ) || !verify(&s).passed()
        );
    }
}

#[test]
fn high_multiplicity_does_not_change_the_points_over_different_radicals() {
    // At x=±sqrt(7) the other coordinate is 1+x or ±sqrt(3).
    for n in 1..=6 {
        let f = format!("(y-x-1)^{n}*(y^2-3)");
        let s = solve_ok(&format!("{{system({{x^2-2*({f})=7}},{{x^2+({f})=7}})}}"));
        assert_eq!(tuples(&s).len(), 6);
    }
}

#[test]
fn a_common_denominator_must_not_add_the_pole_as_a_component() {
    let s = solve_ok(
        "{system({frac({2*x^2+4*x+y^2+y-17},{-x+y+1})=frac({1},{-x+y+1})},{x^2+2*x+y^2+y-15=0})}",
    );
    assert_pairs(&s, &[(-3, 3), (1, -4), (1, 3)]);
}

#[test]
fn the_projection_keeps_the_original_domain_in_both_directions() {
    use math_core::ast::{Constraint, Expr, SymbolId};
    let mut s = solve_ok(
        "{system({frac({2*x^2+4*x+y^2+y-17},{-x+y+1})=frac({1},{-x+y+1})},{x^2+2*x+y^2+y-15=0})}",
    );
    let domain = s.domain.clone();
    s.domain.constraints.clear();
    assert!(!verify(&s).passed());
    s.domain = domain;
    // Every tuple happens to have x != 0. This does not authorize
    // inserting a new assumption in a complete solution.
    s.domain
        .constraints
        .insert(Constraint::non_zero(Expr::Symbol(SymbolId::new("x"))));
    assert!(!verify(&s).passed());
}
