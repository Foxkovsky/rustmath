//! Zeros of the residual, excluded points and the solution's open cells are
//! distinct parts of an interval proof. Check the displayed evidence as well.
use super::{
    Answer, Expr, Obligation, Solution, StepDetail, assert_intervals, assert_no_solution,
    display_intervals, solve_ok, verify,
};
use math_core::ast::{
    BaseSet, Bound, Constraint, CriticalPoint, Interval, SignInterval, SignValue,
};

fn chart(s: &mut Solution) -> (&mut [CriticalPoint], &mut [SignInterval]) {
    let Some(StepDetail::SignChart {
        points, intervals, ..
    }) = s.steps.last_mut().unwrap().detail.as_mut()
    else {
        panic!("missing chart for {:?}", s.problem)
    };
    (points, intervals)
}

#[test]
fn zero_polynomial_needs_no_denominator_or_isolated_roots() {
    super::assert_all_reals("{x-x<=0}");
    super::assert_all_reals("{0*x^2>=0}");
    assert_no_solution("{x-x>0}");
}

#[test]
fn identically_zero_is_not_undefined() {
    for residual in ["0/(x-1)", "(x-1)/(x-1)-1", "(x-1)^0-1", "(x-1)^0-(x-1)^0"] {
        for (relation, selected) in [("<", false), ("<=", true), (">", false), (">=", true)] {
            let proto = format!("{{{residual}{relation}0}}");
            let mut s = solve_ok(&proto);
            let want = if selected {
                vec!["(-inf, 1)", "(1, +inf)"]
            } else {
                vec!["NoSolution"]
            };
            assert_eq!(display_intervals(&s), want, "{proto}");
            assert_eq!(s.domain.constraints.len(), 1, "duplicate hole in {proto}");
            let (points, intervals) = chart(&mut s);
            assert!(
                matches!(points,[point] if point.value==Expr::int(1) && point.is_pole && !point.included)
            );
            assert_eq!(intervals.len(), 2);
            assert!(
                intervals
                    .iter()
                    .all(|i| i.sign == SignValue::Zero && i.selected == selected),
                "{proto}"
            );
            intervals[0].sign = SignValue::Undefined;
            assert!(
                !verify(&s).passed(),
                "{proto} conflated zero with undefined"
            );
        }
    }
}

#[test]
fn isolated_holes_survive_powers_and_cancellation() {
    assert_intervals("{x*x^0>=0}", &["(0, +inf)"]);
    assert_intervals("{(x-1)^0*(x^2-1)<=0}", &["[-1, 1)"]);
    assert_intervals(
        "{((x^2-1)/(x-1))^0*(x+2)>0}",
        &["(-2, -1)", "(-1, 1)", "(1, +inf)"],
    );
    assert_intervals("{(x/(x+1))^0>0}", &["(-inf, -1)", "(-1, 0)", "(0, +inf)"]);
    assert_intervals("{(1/(1/(x-3)))^0>0}", &["(-inf, 3)", "(3, +inf)"]);
    assert_intervals("{((x-1)^0)^0>0}", &["(-inf, 1)", "(1, +inf)"]);
    assert_intervals("{x*(x^0)^0>=0}", &["(0, +inf)"]);
    assert_intervals(
        "{(x^2-1)^0*(x-2)^0>=0}",
        &["(-inf, -1)", "(-1, 1)", "(1, 2)", "(2, +inf)"],
    );
    assert_intervals("{(x-1)^0*(x-2)^2<=0}", &["[2, 2]"]);
    assert_no_solution("{(x+2)^0*(x-1)^0<=0}");
}

#[test]
fn metadata_cannot_move_a_hole_or_invent_a_zero() {
    let source = solve_ok("{(x-1)^0*(x^2-1)<=0}");
    let mut copy = source.clone();
    let (p, v) = chart(&mut copy);
    assert_eq!(p.len(), 2);
    assert!(!p[0].is_pole && p[0].included && p[1].is_pole && !p[1].included);
    assert_eq!(
        v.iter().map(|iv| iv.sign).collect::<Vec<_>>(),
        [SignValue::Pos, SignValue::Neg, SignValue::Pos]
    );
    for i in 0..10 {
        let mut bad = source.clone();
        let (p, v) = chart(&mut bad);
        match i {
            0 => p[1].is_pole = false,
            1 => p[0].included = false,
            2 => p[0].multiplicity += 1,
            3 => v[1].selected = false,
            4 => v[1].sign = SignValue::Zero,
            5 => v[0].test_point = Some(Expr::int(1)),
            6 => v[0].test_value = Some(Expr::int(-123)),
            7 => bad.domain.constraints.clear(),
            8 => bad.domain.insert(Constraint::non_zero(Expr::sym("x"))),
            _ => bad.steps.last_mut().unwrap().detail = None,
        }
        assert!(!verify(&bad).passed(), "mutation {i}");
    }
}

#[test]
fn excluded_sample_does_not_prove_emptiness_or_fill_a_hole() {
    let s = solve_ok("{x^0>0}");
    let mut bad = s.clone();
    let Answer::IntervalSet { intervals, .. } = &mut bad.answer else {
        panic!()
    };
    *intervals = vec![
        Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(0))).unwrap(),
        Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).unwrap(),
    ];
    assert!(!verify(&bad).passed());
    let mut bad = s.clone();
    let last = bad.steps.last_mut().unwrap();
    last.obligation = Obligation::NoSolutionProof;
    last.detail = None;
    bad.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(!verify(&bad).passed());
}
