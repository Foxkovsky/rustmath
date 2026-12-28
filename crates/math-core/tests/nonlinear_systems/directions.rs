//! Homogeneous binary forms and real scales along a direction.
use super::{Answer, StepDetail, assert_pairs, pair, solve_ok, tuples, verify};
use math_core::{ast::BaseSet, canon::QuadSurd, num::Rat};

#[test]
fn the_coordinate_axis_is_a_separate_direction() {
    // At x=0 a pair remains outside every chart using y/x.
    let s = solve_ok("{system({y^6=1},{x*(x-y)^5=0})}");
    assert_pairs(&s, &[(-1, -1), (0, -1), (0, 1), (1, 1)]);
    let t = solve_ok("{system({x^5=1},{(x-y)^5=0})}");
    assert_pairs(&t, &[(1, 1)]);
    let u = solve_ok("{system({x^8+y^8=-1},{x^8-y^8=-1})}");
    assert!(matches!(
        u.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
}

#[test]
fn a_common_direction_with_no_scale_must_be_removed() {
    // y/x=-1 makes both left sides vanish. The two valid slopes
    // are 2 and 1/2.
    let mut s = solve_ok("{system({x^3+y^3=9},{x*y*(x+y)=6})}");
    assert_pairs(&s, &[(1, 2), (2, 1)]);
    let Some(StepDetail::SubProof(p)) = &mut s.steps[1].detail else {
        panic!("missing elimination")
    };
    let Answer::RootSet { roots, .. } = &mut p.answer else {
        panic!("directions")
    };
    assert_eq!(roots.len(), 2);
    roots.remove(0);
    assert!(!verify(&s).passed());
}

#[test]
fn real_scales_are_recovered_in_the_field_of_the_direction() {
    for d in 3..=8 {
        // X=x+y has X^d=1 and y²=2X². Recover X=±1 with
        // the positive sign mandatory at odd degrees.
        let s = solve_ok(&format!(
            "{{system({{(x+y)^{d}=1}},{{(x+y)^{}*(y^2-2*(x+y)^2)=0}})}}",
            d - 2
        ));
        assert_eq!(tuples(&s).len(), if d % 2 == 0 { 4 } else { 2 });
        for t in tuples(&s) {
            let (x, y) = pair(t, "x", "y");
            let x = QuadSurd::try_from_expr(&x).unwrap().unwrap();
            let y = QuadSurd::try_from_expr(&y).unwrap().unwrap();
            let u = x.checked_add(&y).unwrap();
            assert_eq!(u.checked_pow(d).unwrap(), QuadSurd::from_rat(&Rat::one()));
            assert_eq!(
                y.checked_pow(2).unwrap(),
                QuadSurd::from_rat(&Rat::from_i64(2))
            );
        }
    }
}

#[test]
fn the_count_detects_a_missing_tuple_even_if_the_line_is_removed_with_it() {
    let mut s = solve_ok("{system({x^4-y^4=15},{x^3*y-x*y^3=6})}");
    assert_pairs(&s, &[(-2, -1), (2, 1)]);
    let Answer::SolutionTuples { tuples, .. } = &mut s.answer else {
        panic!("tuples")
    };
    tuples.pop();
    let Some(StepDetail::Calculations(v)) = &mut s.steps[2].detail else {
        panic!("missing work")
    };
    v.pop();
    assert!(!verify(&s).passed());
}

#[test]
fn high_odd_powers_and_a_zero_right_hand_side() {
    let s = solve_ok("{system({x^4*y^3+x^3*y^4=24},{2*x^4*y^3-x^3*y^4=0})}");
    assert_pairs(&s, &[(1, 2)]);
}

#[test]
fn the_only_direction_can_be_vertical() {
    // X=x+y has X^4=49, and x X^3=0. Eliminating on x!=0
    // leaves no value of y/x, while both vertical points remain.
    for p in [
        "{system({3*x^4+11*x^3*y+15*x^2*y^2+9*x*y^3+2*y^4=98},{-x^3*y-3*x^2*y^2-3*x*y^3-y^4=-49})}",
        "{system({3*x^4-10*x^3*y+12*x^2*y^2-6*x*y^3+y^4=36},{2*x^4-6*x^3*y+6*x^2*y^2-2*x*y^3=0})}",
        "{system({y^6=1},{x*y^5=0})}",
    ] {
        let s = solve_ok(p);
        assert_eq!(tuples(&s).len(), 2);
        for t in tuples(&s) {
            assert_eq!(pair(t, "x", "y").0, super::Expr::int(0));
        }
    }
}

#[test]
fn expanded_forms_have_the_same_quadratic_directions_as_their_factors() {
    let s = solve_ok("{system({x^3+3*x^2*y+3*x*y^2+y^3=1},{6*x^3+20*x^2*y+21*x*y^2+7*y^3=1})}");
    assert_eq!(tuples(&s).len(), 2);
    for t in tuples(&s) {
        let x = pair(t, "x", "y").0;
        assert_eq!(
            QuadSurd::try_from_expr(&x)
                .unwrap()
                .unwrap()
                .checked_pow(2)
                .unwrap(),
            QuadSurd::from_rat(&Rat::from_i64(6))
        );
    }
}

#[test]
fn the_projection_alone_cannot_justify_an_empty_answer() {
    // All four points are required, two outside the affine chart.
    let mut s = solve_ok("{system({y^6=1},{x*(x-y)^5=0})}");
    s.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    s.steps.truncate(2);
    assert!(!verify(&s).passed(), "incorrect scale count");
    s.steps.pop();
    assert!(!verify(&s).passed(), "truncated trace");
    s.steps[0].kind = math_core::ast::StepKind::Conclusion;
    assert!(
        !verify(&s).passed(),
        "elimination masquerading as a conclusion"
    );
}

#[test]
fn an_altered_projection_cannot_authorize_the_same_answer() {
    let mut s = solve_ok("{system({x^3+y^3=9},{x*y*(x+y)=6})}");
    let other = solve_ok("{system({x^3+y^3=28},{x*y*(x+y)=12})}");
    s.steps[0].after = other.steps[0].after.clone();
    s.steps[1] = other.steps[1].clone();
    s.steps.truncate(2);
    assert!(!verify(&s).passed());
}

#[test]
fn the_projection_cannot_borrow_the_missing_solve_step() {
    let mut s = solve_ok("{system({x^4-y^4=15},{x^3*y-x*y^3=6})}");
    let Answer::SolutionTuples { tuples, .. } = &mut s.answer else {
        panic!("tuples")
    };
    tuples.pop();
    let Some(StepDetail::Calculations(v)) = &mut s.steps[2].detail else {
        panic!("work")
    };
    v.pop();
    let solve = s.steps.remove(1);
    s.steps[0].detail = solve.detail;
    assert!(!verify(&s).passed());
}
