//! Comparisons of two logarithms preserve two separate positivity conditions.
use super::{Answer, StepDetail, assert_intervals, assert_no_solution, solve_ok, verify};
use math_core::ast::{Bound, Expr, Interval};

fn comparison(inner: &str, outer: &str, op: &str) -> String {
    let t = format!("log({{x}},{{{inner}}})");
    format!("{{log({{3*{t}-{t}^2+4}},{{{outer}}}){op}log({{8-2*{t}}},{{{outer}}})}}")
}

#[test]
fn the_zero_of_both_arguments_is_excluded_on_either_side() {
    let input = comparison("2", "10", ">");
    assert_intervals(&input, &["(2, 16)"]);
    assert_intervals(&comparison("2", "10", ">="), &["[2, 16)"]);
    assert_intervals(&comparison("2", "10", "<="), &["(1/2, 2]"]);
    let system = format!("{{system({input},{{x>1}})}}");
    assert_intervals(&system, &["(2, 16)"]);
}

#[test]
fn inner_and_outer_bases_reverse_different_comparisons() {
    assert_intervals(&comparison("1/2", "10", ">"), &["(1/16, 1/2)"]);
    assert_intervals(&comparison("2", "1/2", ">="), &["(1/2, 2]"]);
    assert_intervals(&comparison("1/2", "1/2", ">="), &["[1/2, 2)"]);
    assert_intervals(
        "{log({2*log({x},{4})-2},{3})>log({log({x},{2})-3},{3})}",
        &["(8, +inf)"],
    );
}

#[test]
fn the_logarithm_of_a_ratio_can_allow_two_negative_factors() {
    assert_no_solution("{log({log({x},{2})-2},{10})<log({log({x},{2})-3},{10})}");
    assert_intervals(
        "{log({frac({log({x},{2})-2},{log({x},{2})-3})},{10})<0}",
        &["(0, 4)"],
    );
}

#[test]
fn a_common_zero_is_a_hole_even_if_the_polynomial_difference_vanishes() {
    let mut s = solve_ok(&comparison("2", "10", ">="));
    let last = s.steps.last().unwrap();
    let Some(StepDetail::SignChart { points, .. }) = &last.detail else {
        panic!("missing chart")
    };
    let hole = points.iter().find(|p| p.value == Expr::int(16)).unwrap();
    assert!(hole.is_pole && !hole.included);
    let Answer::IntervalSet { intervals, .. } = &mut s.answer else {
        panic!()
    };
    intervals[0] =
        Interval::new(Bound::closed(Expr::int(2)), Bound::closed(Expr::int(16))).unwrap();
    assert!(!verify(&s).passed());
}
