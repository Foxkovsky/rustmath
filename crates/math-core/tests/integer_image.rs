//! Sums of the distinct integer values attained on a closed real interval.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::{
    Answer, Confidence, Expr, Opts, Solution, parse_protocol, solve, to_expr_for_solve, verify,
};
fn range(body: &str, lo: &str, hi: &str) -> Expr {
    let interval = format!("{{function({{interval_cc}},{{{lo}}},{{{hi}}})}}");
    let domain = format!("{{function({{set_in}},{{x}},{interval})}}");
    let image = format!("{{function({{set_builder}},{{{body}}},{domain})}}");
    let ints = format!("{{function({{set_inter}},{{function({{set_Z}},{{0}})}},{image})}}");
    let expr = format!("{{function({{sum_cond}},{{function({{set_in}},{{y}},{ints})}},{{y}})}}");
    to_expr_for_solve(&parse_protocol(&expr).unwrap()).unwrap()
}
fn check(body: &str, lo: &str, hi: &str, total: i64) -> Solution {
    let s = solve(&range(body, lo, hi), &Opts::new())
        .unwrap_or_else(|e| panic!("{body} on [{lo},{hi}]: {e:?}"));
    assert!(verify(&s).passed());
    assert_eq!(s.confidence, Confidence::Proved);
    assert_eq!(
        s.answer,
        Answer::Expr(Expr::int(total)),
        "{body} on [{lo},{hi}]"
    );
    s
}
const PARABOLA: &str = "frac({x},{root2({5})})-frac({x^2},{20})+6";

#[test]
fn a_large_irrational_bound_has_no_search_window() {
    check("1000000*root2({2})*x", "0", "1", 999999911791);
    check("2000000*root2({2})*x", "0", "1", 4000001061378);
    check("-1000000*root2({2})*x", "0", "1", -999999911791);
    check("1000000*root2({2})+x", "0", "1", 1414214);
    check("-1000000*root2({2})+x", "0", "1", -1414213);
}

#[test]
fn the_checker_rejects_the_previous_clipped_sum() {
    let mut s = solve(&range("1000000*root2({2})*x", "0", "1"), &Opts::new()).unwrap();
    let wrong = Expr::int(500000500000);
    s.steps.last_mut().unwrap().after = wrong.clone();
    s.answer = Answer::Expr(wrong);
    assert!(!verify(&s).passed());
}

#[test]
fn a_vertex_inside_the_interval_can_attain_an_integer() {
    check(PARABOLA, "2", "12", 18);
    check("7-(x-2*root2({5}))^2/20", "2", "12", 18);
    check("x^2", "1", "2", 10);
    check("(2*x-1)^2", "0", "1", 1);
    check("3-x*x", "-1", "1", 5);
}

#[test]
fn empty_and_symmetric_ranges_are_different_even_when_their_sums_are_zero() {
    let empty = check("x^2+1/3", "0", "1/2", 0);
    let cancel = check("2*x", "-1", "1", 0);
    assert_ne!(
        empty.steps.last().unwrap().rule,
        cancel.steps.last().unwrap().rule
    );
    check("x^2", "-3", "-3", 9);
    check("x+1/3", "0", "0", 0);
}

#[test]
fn an_interval_can_contain_more_than_i64_max_integers() {
    check("x", "-9000000000000000000", "9000000000000000000", 0);
    check(
        "x",
        "-9000000000000000000",
        "8999999999999999999",
        -9000000000000000000,
    );
}

#[test]
fn a_hole_in_the_expression_requires_a_separate_analysis() {
    for body in ["x+x^0", "(x-1)^0+x", "(x-1)/(x-1)+x", "x+0/(x-1)"] {
        assert!(
            solve(&range(body, "-1", "2"), &Opts::new()).is_err(),
            "{body}"
        );
    }
}

fn poison(s: &Solution, f: impl FnOnce(&mut Solution)) {
    let mut bad = s.clone();
    f(&mut bad);
    assert!(!verify(&bad).passed());
}

#[test]
fn the_proof_requires_both_bounds_and_every_integer_between_them() {
    let s = check("(2*x-1)^2", "0", "1", 1);
    let [image, interval, sum] = s.steps.as_slice() else {
        panic!("incomplete proof")
    };
    assert_eq!(image.rule.as_str(), "nt_quad_image");
    assert_eq!(
        interval.args,
        vec![Expr::int(0), Expr::int(1), Expr::int(2)]
    );
    assert_eq!(sum.rule.as_str(), "nt_range_sum");
    // Discarding zero preserves the sum, but gives a wrong lower bound.
    let constant = check("1", "0", "1", 1);
    poison(&s, |bad| {
        bad.steps[1].args.clone_from(&constant.steps[1].args);
        bad.steps[1].after.clone_from(&constant.steps[1].after);
        bad.steps[2] = constant.steps[2].clone();
    });
    poison(&s, |bad| {
        bad.steps[0].args.swap(0, 1);
    });
    poison(&s, |bad| {
        // Keep both endpoints and their values, omitting the stationary point.
        bad.steps.clone_from(&constant.steps);
        bad.steps[0].before = bad.problem.clone();
    });
    let restricted = check("x^2", "1", "2", 10);
    let extended = check("x^2", "0", "2", 10);
    poison(&restricted, |bad| {
        bad.steps.clone_from(&extended.steps);
        bad.steps[0].before = bad.problem.clone();
    });
    let empty = check("x^2+1/3", "0", "1/2", 0);
    poison(&empty, |bad| bad.steps[1].args.fill(Expr::int(0)));
    poison(&empty, |bad| {
        bad.steps[1].args = vec![Expr::int(2), Expr::int(0)]
    });
}

#[test]
fn the_frame_binds_every_reduction_and_the_answer_to_the_query() {
    let s = check(PARABOLA, "2", "12", 18);
    for i in 0..3 {
        poison(&s, |bad| {
            bad.steps.remove(i);
        });
        poison(&s, |bad| {
            bad.steps[i].rule = math_core::RuleId::new("nt_sum_cond")
        });
        poison(&s, |bad| bad.steps[i].confidence = Confidence::Numeric);
        poison(&s, |bad| bad.steps[i].substeps.push(s.steps[0].clone()));
    }
    poison(&s, |bad| bad.domain.base_set = math_core::BaseSet::Real);
    poison(&s, |bad| bad.method = math_core::MethodId::InequalitySystem);
    poison(&s, |bad| {
        bad.target_vars.push(math_core::SymbolId::new("x"))
    });
    poison(&s, |bad| bad.steps[1].args[2] = Expr::int(4));
    poison(&s, |bad| bad.steps[2].before = Expr::int(18));
    poison(&s, |bad| bad.answer = Answer::Expr(Expr::int(17)));
}

#[test]
fn endpoints_are_closed_and_can_be_irrational() {
    check("-10000000+root2({2})*x^2", "-1", "1", -19999999);
    check("(x+1)^2", "-1-root2({2})", "-1+root2({2})", 3);
    check("2*x-1", "-1", "1", -5);
    check("x^2", "-1", "0", 1);
    check("-x^2", "-1", "0", -1);
    check("(x+2)^2-3", "-3", "-2", -5);
    for body in ["0^0+x", "0*(1/0)+x", "0*x^0+x", "x/(1-1)"] {
        assert!(
            solve(&range(body, "-1", "2"), &Opts::new()).is_err(),
            "{body}"
        );
    }
}
