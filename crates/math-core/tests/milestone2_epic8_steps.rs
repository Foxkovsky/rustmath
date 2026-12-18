//! Worked calculations and sign partitions must survive independent replay.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{Confidence, Expr, Opts, Solution, StepDetail};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn checked(text: &str) -> Solution {
    let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let solution = solve(&input, &Opts::new()).unwrap();
    assert_eq!(solution.confidence, Confidence::Proved, "{text}");
    assert!(verify(&solution).passed(), "{text}");
    solution
}

#[test]
fn worked_calculations_reject_forged_results() {
    for text in [
        r"{(1+imag({}))*root2({2})}",
        r"{integralrightdash({x^2+2*x},{x},{1},{3})}",
        r"{integral({frac({1},{(x^2+1)^2})},{x})}",
        r"{x^2*nderivation_diff({x},{2},{y})+x*derivation_diff({x},{y})+y=0}",
        r"{root2({3})*sin({x})+cos({x})=3}",
        r"{-2^(x+2)+4^x+3>=0}",
    ] {
        let mut solution = checked(text);
        let Some(StepDetail::Calculations(lines)) = &mut solution.steps[0].detail else {
            panic!("missing calculation for {text}");
        };
        *lines[0].chain.last_mut().unwrap() = Expr::int(42);
        assert!(!verify(&solution).passed(), "{text}");
    }
}

#[test]
fn exponential_charts_reject_wrong_selection_including_rootless_cells() {
    for text in [r"{2^(3*x+4)>4^(x-5)}", r"{2^x<=0}", r"{-1<2^x}"] {
        let mut solution = checked(text);
        let Some(StepDetail::SignChart { intervals, .. }) = &mut solution.steps[0].detail else {
            panic!("missing sign chart for {text}");
        };
        intervals[0].selected = !intervals[0].selected;
        assert!(!verify(&solution).passed(), "{text}");
    }
}

#[test]
fn factorials_under_sums_need_a_valid_expansion() {
    let mut solution = checked(r"{frac({(factorial({6})+factorial({7}))},{factorial({5})})}");
    assert_eq!(solution.steps.len(), 2);
    solution.steps[0].after = Expr::int(42);
    assert!(!verify(&solution).passed());
}
