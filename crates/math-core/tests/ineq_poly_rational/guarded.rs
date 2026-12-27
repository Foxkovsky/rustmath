//! A zeroth power may remove an isolated root, a whole cell or every point.
use super::{
    Answer, Confidence, Expr, Interval, Obligation, StepDetail, assert_intervals,
    assert_no_solution, solve_ok, verify,
};
use math_core::ast::{BaseSet, Bound, RuleId, SignValue};

#[test]
fn compare_powers_on_the_inherited_domain() {
    assert_intervals("{2^(x^0)<=2}", &["(-inf, 0)", "(0, +inf)"]);
    assert_intervals("{2^((x+1)^0)<=2^x}", &["[1, +inf)"]);
    assert_intervals(
        "{3^((x^2-4)^0)<=3}",
        &["(-inf, -2)", "(-2, 2)", "(2, +inf)"],
    );
    assert_intervals("{(1/4)^(x*(x-2)^0)<(1/2)^3}", &["(3/2, 2)", "(2, +inf)"]);
    assert_intervals("{2^(x*(x+1)^0)>=1/4}", &["[-2, -1)", "(-1, +inf)"]);
    assert_intervals("{2^x>=4^((x-1)^0/2)}", &["(1, +inf)"]);
    assert_intervals(
        "{8^(x+(x-2)^0)<=4^(3/2*(x+1)*(x+3)^0)}",
        &["(-inf, -3)", "(-3, 2)", "(2, +inf)"],
    );
    assert_intervals(
        "{2^(x*((x-2)/(x-1))^0)<=4^x}",
        &["[0, 1)", "(1, 2)", "(2, +inf)"],
    );
    assert_intervals(
        "{2^(x+(x-1)^0+0/(x-5))<=2^(x+(x-2)^0+1/(x-7)-1/(x-7))}",
        &["(-inf, 1)", "(1, 2)", "(2, 5)", "(5, 7)", "(7, +inf)"],
    );
    assert_no_solution("{2^(x^0)<2}");
    assert_no_solution("{2^((x^0-1)^0)<4}");
}

#[test]
fn a_squared_radical_guard_can_exclude_cells_or_isolated_points() {
    // Squaring sqrt(1-x)=x also produces the negative conjugate. Keep it.
    assert_intervals(
        "{(root2({1-x})-x)^0<=1}",
        &["(-inf, (1/2)*sqrt(5) - 1/2)", "((1/2)*sqrt(5) - 1/2, 1]"],
    );
    assert_intervals("{abs({x})^0>=0}", &["(-inf, 0)", "(0, +inf)"]);
    assert_intervals("{(root2({x^2})+x)^0-1>=0}", &["(0, +inf)"]);
    assert_intervals("{(root2({x^2})-x)^0>0}", &["(-inf, 0)"]);
    assert_intervals("{(abs({x})-x)^0>0}", &["(-inf, 0)"]);
    assert_intervals(
        "{(root2({4-x^2})-1)^0*(x^2-3)>=0}",
        &["[-2, -sqrt(3))", "(sqrt(3), 2]"],
    );
    assert_intervals("{(1+root2({-x^2}))^0>0}", &["[0, 0]"]);
    assert_intervals("{root2({x*(x-1)^0})<2}", &["[0, 1)", "(1, 4)"]);
}

#[test]
fn exponent_guards_and_reduced_expressions_contribute_different_cuts() {
    assert_intervals("{(2^x-2)^0*(4^x-1)>=0}", &["[0, 1)", "(1, +inf)"]);
    assert_intervals("{(2^x-2^(1))^0*(x+1)>0}", &["(-1, 1)", "(1, +inf)"]);
    assert_no_solution("{(2^(x+1)-2^(x+1))^0*(x+1)>0}");
}

#[test]
fn an_unannotated_numeric_claim_cannot_bridge_an_excluded_point() {
    let source = solve_ok("{(2^x-2^(1))^0*(x+1)>0}");
    let mut bad = source.clone();
    let Answer::IntervalSet { intervals, .. } = &mut bad.answer else {
        panic!()
    };
    *intervals = vec![Interval::new(Bound::open(Expr::int(-1)), Bound::pos_inf()).unwrap()];
    assert!(!verify(&bad).passed());
    let mut step = bad.steps.pop().unwrap();
    step.before = bad.problem.clone();
    step.after = bad.problem.clone();
    step.confidence = Confidence::Numeric;
    step.rule = RuleId::new("ineq_rational_sign_chart");
    step.detail = None;
    bad.steps = vec![step];
    bad.confidence = Confidence::Numeric;
    assert!(!verify(&bad).passed());
}

#[test]
fn verifier_reconstructs_all_guard_and_equality_boundaries() {
    let src = solve_ok("{(root2({x^2})+x)^0-1>=0}");
    for i in 0..6 {
        let mut bad = src.clone();
        let step = bad.steps.last_mut().unwrap();
        let Some(StepDetail::SignChart {
            points, intervals, ..
        }) = step.detail.as_mut()
        else {
            panic!()
        };
        assert_eq!(points.len(), 1);
        assert!(points[0].is_pole);
        assert_eq!(intervals[0].sign, SignValue::Undefined);
        assert_eq!(intervals[1].sign, SignValue::Zero);
        match i {
            0 => points[0].is_pole = false,
            1 => intervals[0].sign = SignValue::Zero,
            2 => intervals[1].selected = false,
            3 => bad.domain.constraints.clear(),
            4 => step.detail = None,
            _ => {
                bad.answer = Answer::NoSolution {
                    base_set: BaseSet::Real,
                };
                step.obligation = Obligation::NoSolutionProof;
            }
        }
        assert!(!verify(&bad).passed(), "mutation {i}");
    }
}

#[test]
fn guarded_comparisons_show_the_algebra_before_the_chart() {
    for (problem, expected) in [
        (
            "{2^(x*x^0)<=4^x}",
            [
                "ineq_nonzero_power",
                "ineq_common_base",
                "ineq_exp_compare_exponents",
            ],
        ),
        (
            "{frac({x^2+2},{root2({x^2+x^0})})>=2}",
            [
                "ineq_nonzero_power",
                "ineq_square_positive",
                "kernel_combine_like_terms",
            ],
        ),
    ] {
        let s = solve_ok(problem);
        let rules: Vec<_> = s.steps.iter().map(|step| step.rule.as_str()).collect();
        assert_eq!(rules.len(), 6, "{problem}: {rules:?}");
        assert_eq!(&rules[1..4], expected.as_slice(), "{problem}");
        for (i, pair) in s.steps.windows(2).enumerate() {
            assert_eq!(pair[0].after, pair[1].before, "broken link at {i}");
        }
        let fourth = &s.steps[3].after;
        let expected = if problem.starts_with("{2^") {
            "{x<=2*x}"
        } else {
            "{x^4>=0}"
        };
        assert_eq!(
            math_core::canon(fourth).unwrap(),
            math_core::canon(&super::expression(expected)).unwrap()
        );
    }
}

#[test]
fn each_rewrite_is_checked_before_using_the_final_answer() {
    use math_core::ast::SymbolId;
    use math_core::verify::{VerificationContext, verify_step};
    let x = SymbolId::new("x");
    for (input, rule, after) in [
        ("{2^(x*x^0)<=4^x}", "ineq_nonzero_power", "{2^(x+1)<=4^x}"),
        ("{2^(x*x^0)<=4^x}", "ineq_common_base", "{2^x<=2^(3*x)}"),
        (
            "{(1/4)^(x*(x-2)^0)<(1/2)^3}",
            "ineq_common_base",
            "{2^(2*x)<2^(-3)}",
        ),
        ("{2^(x*x^0)<=4^x}", "ineq_exp_compare_exponents", "{x>=2*x}"),
        (
            "{frac({x^2+2},{root2({x^2+x^0})})>=2}",
            "ineq_square_positive",
            "{(x^2+2)^2>=2*(x^2+1)}",
        ),
    ] {
        let s = solve_ok(input);
        let ctx = VerificationContext::new(&s.problem, Some(&x), &[], &s.domain, None);
        let mut step = s
            .steps
            .iter()
            .find(|step| step.rule.as_str() == rule)
            .unwrap()
            .clone();
        assert!(
            verify_step(&ctx, &step, 1).failure.is_none(),
            "{input} {rule}"
        );
        step.after = super::expression(after);
        assert!(
            verify_step(&ctx, &step, 1).failure.is_some(),
            "{input} {rule}"
        );
    }
    let negative = solve_ok("{frac({-x^2-2},{root2({x^2+x^0})})>=2}");
    assert!(
        !negative
            .steps
            .iter()
            .any(|s| s.rule.as_str() == "ineq_square_positive")
    );
    let positive = solve_ok("{frac({x^2+2},{root2({x^2+x^0})})>=2}");
    let mut invalid = positive
        .steps
        .iter()
        .find(|s| s.rule.as_str() == "ineq_square_positive")
        .unwrap()
        .clone();
    invalid.before = super::expression("{frac({-x^2-2},{root2({x^2+1})})>=2}");
    let ctx = VerificationContext::new(&negative.problem, Some(&x), &[], &negative.domain, None);
    assert!(verify_step(&ctx, &invalid, 1).failure.is_some());
}
