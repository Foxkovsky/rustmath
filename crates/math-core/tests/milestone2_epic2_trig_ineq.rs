//! Complete periodic sets and real sign cells.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{Answer, BaseSet, Confidence, Expr, Opts, Solution, StepDetail};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};
const PROBLEMS: &[&str] = &[
    r"{sin({2*x})+cos({2*x})=root2({2})*sin({3*x})}",
    r"{cos({3*x})-sin({x})=root2({3})*(cos({x})-sin({3*x}))}",
    r"{2*(cos({4*x})-sin({x})*cos({3*x}))=sin({4*x})+sin({2*x})}",
    r"{sin({2*x})*sin({6*x})-cos({2*x})*cos({6*x})=-root2({2})*sin({3*x})*cos({8*x})}",
    r"{tan({2*x})*cos({3*x})+sin({3*x})+root2({2})*sin({5*x})=0}",
    r"{cos({x})^58+sin({x})^40=1}",
    r"{system({<({1},{2^(x*(x+2))})},{<({2^(x*(x+2))},{8})})}",
    r"{system({<({(frac({729},{1000000}))^3},{(frac({3},{10}))^(x^2-5*x+4)})},{<({(frac({3},{10}))^(x^2-5*x+4)},{frac({100},{9})})})}",
    r"{root2({frac({3*x-1},{2-x})})<1}",
    r"{frac({x^2+2},{root2({x^2+1})})>=2}",
    r"{frac({root2({1-2*x+x^2})+x},{x})>0}",
    r"{2*log({x},{10})<(log({x},{10}))^2}",
    r"{log({frac({6},{x})},{10})>log({x+5},{10})}",
    r"{log({1+log({x},{frac({1},{3})})},{2})<1}",
    r"{frac({1-log({x},{4})},{1+log({x},{2})})<=frac({1},{2})}",
    r"{log({log({x},{3})},{frac({1},{2})})>1}",
];
fn checked(text: &str) -> Solution {
    let expr = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let s = solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    let report = verify(&s);
    assert!(report.passed(), "{text}: {report:?}");
    assert_eq!(s.confidence, Confidence::Proved, "{text}");
    s
}
#[test]
fn periodic_families_require_coverage() {
    for (text, n) in PROBLEMS.iter().zip([2, 2, 1, 3, 3, 1]) {
        let mut s = checked(text);
        assert!(s.steps.len() >= 2);
        let Answer::PeriodicSet { families, .. } = &mut s.answer else {
            panic!()
        };
        assert_eq!(families.len(), n);
        families.pop();
        assert!(!verify(&s).passed(), "{text}");
    }
}
#[test]
fn multiple_angle_and_projective_roots() {
    for text in [
        "{sin({x})^2+sin({x})*cos({x})-2*cos({x})^2=0}",
        "{sin({x})^3-3*sin({x})*cos({x})^2=0}",
        "{sin({x})^2+3*sin({x})*cos({x})+2*cos({x})^2=1}",
        "{cos({x})^2+sin({x})*cos({x})=0}",
        r"{sin({frac({\pi},{2})+2*x})=0}",
        r"{sin({\pi+2*x})=0}",
        "{sin({2*x})+sin({3*x})=0}",
    ] {
        let mut s = checked(text);
        assert!(s.steps.len() >= 2, "{text}");
        let Answer::PeriodicSet { families, .. } = &mut s.answer else {
            panic!()
        };
        families[0].period = Expr::int(0);
        assert!(!verify(&s).passed());
    }
}
#[test]
fn poles_and_real_domain_are_mandatory() {
    let mut s = checked(PROBLEMS[4]);
    s.domain.constraints.clear();
    assert!(!verify(&s).passed());
    let mut s = checked(PROBLEMS[5]);
    s.domain.base_set = BaseSet::Complex;
    assert!(!verify(&s).passed());
}
#[test]
fn radical_and_logarithmic_charts_are_checked() {
    for text in &PROBLEMS[8..] {
        let mut s = checked(text);
        assert!(
            s.steps
                .iter()
                .any(|v| matches!(v.detail, Some(StepDetail::DomainGuards(_))))
        );
        let Some(StepDetail::SignChart { intervals, .. }) = &mut s.steps.last_mut().unwrap().detail
        else {
            panic!("{text}")
        };
        intervals[0].selected = !intervals[0].selected;
        assert!(!verify(&s).passed(), "{text}");
    }
}
#[test]
fn open_endpoints_and_poles_cannot_be_filled() {
    for text in &PROBLEMS[6..] {
        let mut s = checked(text);
        let Answer::IntervalSet { intervals, .. } = &mut s.answer else {
            panic!()
        };
        intervals.clear();
        assert!(!verify(&s).passed());
    }
}

#[test]
fn a_missing_reduction_cannot_hide_a_partial_periodic_answer() {
    for input in [
        PROBLEMS[5],
        "{cos({x})^2+sin({x})*cos({x})=0}",
        r"{sin({frac({\pi},{2})+2*x})=0}",
        "{sin({2*x})+sin({3*x})=0}",
    ] {
        let mut s = checked(input);
        let Answer::PeriodicSet { families, .. } = &mut s.answer else {
            panic!()
        };
        if families.len() > 1 {
            families.pop();
        } else {
            families[0].period = Expr::Const(math_core::ast::MathConst::Pi);
        }
        let mut step = s.steps.pop().unwrap();
        step.after = s.problem.clone();
        step.before = s.problem.clone();
        s.steps = vec![step];
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn compound_comparisons_bind_and_verify_each_chart() {
    for input in &PROBLEMS[6..8] {
        let mut s = checked(input);
        let Some(StepDetail::CaseSplit { items, .. }) = &mut s.steps[0].detail else {
            panic!()
        };
        items[1] = items[0].clone();
        assert!(!verify(&s).passed(), "{input}");
        let mut s = checked(input);
        let Some(StepDetail::CaseSplit { items, .. }) = &mut s.steps[0].detail else {
            panic!()
        };
        let math_core::ast::CaseItem::Branch { subproof, .. } = &mut items[0] else {
            panic!()
        };
        let Some(StepDetail::SignChart { intervals, .. }) =
            &mut subproof.steps.last_mut().unwrap().detail
        else {
            panic!()
        };
        intervals[0].selected = !intervals[0].selected;
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn domain_is_not_an_extra_assumption() {
    for input in [PROBLEMS[0], PROBLEMS[5], PROBLEMS[8], PROBLEMS[12]] {
        let mut s = checked(input);
        s.domain
            .constraints
            .insert(math_core::ast::Constraint::negative(Expr::sym("x")));
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn interval_proof_cannot_replace_the_problem_or_discard_the_chart() {
    for input in &PROBLEMS[6..] {
        let mut s = checked(input);
        let last = s.steps.last_mut().unwrap();
        last.after = Expr::int(42);
        assert!(!verify(&s).passed(), "{input}");
        let mut s = checked(input);
        s.steps.last_mut().unwrap().detail = None;
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn critical_value_lines_match_the_checked_sign_chart() {
    for input in &PROBLEMS[8..] {
        let mut s = checked(input);
        let Some(StepDetail::Calculations(lines)) = &mut s.steps[1].detail else {
            panic!()
        };
        lines[0].chain = vec![Expr::int(42)];
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn direct_periodic_claims_require_all_unit_circle_roots() {
    let mut s = checked("{sin({17*x})=0}");
    let Answer::PeriodicSet { families, .. } = &mut s.answer else {
        panic!()
    };
    families.pop();
    assert!(!verify(&s).passed());
    for text in ["{sin({29*x})=0}", "{sin({x})*(3*cos({x})-1)=0}"] {
        let mut s = checked("{sin({x})=0}");
        s.problem = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut step = s.steps.pop().unwrap();
        step.before = s.problem.clone();
        step.after = s.problem.clone();
        s.steps = vec![step];
        assert!(!verify(&s).passed(), "{text}");
    }
}

#[test]
fn sign_charts_must_not_erase_zero_power_holes() {
    use math_core::ast::{Bound, Interval};
    // For 0 <= x/(2-x) < 1, x=0 is the only removable endpoint.
    // The original x^0 forbids it regardless of any simplification.
    let mut sol = checked("{root2({frac({x*x^0},{2-x})})<1}");
    let Answer::IntervalSet { intervals, .. } = &mut sol.answer else {
        panic!("expected interval")
    };
    let open = Interval::new(Bound::open(Expr::int(0)), Bound::open(Expr::int(1))).unwrap();
    assert_eq!(intervals.as_slice(), &[open]);
    intervals[0] = Interval::new(Bound::closed(Expr::int(0)), Bound::open(Expr::int(1))).unwrap();
    assert!(!verify(&sol).passed());
    let left = Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).unwrap();
    let right = Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).unwrap();
    for (text, expected) in [
        (
            "{frac({x^2+2},{root2({x^2+x^0})})>=2}",
            vec![left, right.clone()],
        ),
        ("{2^(x*x^0)<=4^x}", vec![right]),
    ] {
        let mut sol = checked(text);
        let Answer::IntervalSet { intervals, .. } = &mut sol.answer else {
            panic!("expected intervals for {text}")
        };
        assert_eq!(*intervals, expected);
        *intervals = vec![Interval::new(Bound::closed(Expr::int(0)), Bound::pos_inf()).unwrap()];
        assert!(!verify(&sol).passed(), "{text}");
    }
}
