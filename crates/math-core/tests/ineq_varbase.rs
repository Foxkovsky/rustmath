//! Variable-base logarithmic & exponential inequality tests and adversarial TCB rejections.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Bound, Confidence, Interval, MethodId, Opts, to_expr};
use math_core::parser::parse_protocol;
use math_core::verify::verify;
use math_core::{Expr, solve_with_report};

fn solve_intervals(protocol: &str) -> (math_core::ast::Solution, Vec<Interval>) {
    let parsed = parse_protocol(protocol).unwrap();
    let problem = to_expr(&parsed).unwrap();
    let (solution, report) = solve_with_report(&problem, &Opts::new()).unwrap();
    assert!(report.passed(), "{protocol}: {report:?}");
    assert_eq!(solution.confidence, Confidence::Proved, "{protocol}");
    assert_eq!(
        solution.method,
        MethodId::InequalityTranscendental,
        "{protocol}"
    );
    let Answer::IntervalSet { intervals, .. } = solution.answer.clone() else {
        panic!(
            "expected IntervalSet for {protocol}, got {:?}",
            solution.answer
        );
    };
    (solution, intervals)
}

#[test]
fn solves_and_verifies_variable_base_log_and_exp_inequalities() {
    // 1. log_{x-3}(x-1) < 2  =>  (3, 4) U (5, +inf)
    let (_, i1) = solve_intervals("{log({x-1},{x-3})<2}");
    assert_eq!(
        i1,
        vec![
            Interval::new(Bound::open(Expr::int(3)), Bound::open(Expr::int(4))).unwrap(),
            Interval::new(Bound::open(Expr::int(5)), Bound::pos_inf()).unwrap(),
        ]
    );

    // 2. x^(-3x-8) > x^7  =>  (0, 1)
    let (_, i2) = solve_intervals("{x^(-3*x-8)>x^7}");
    assert_eq!(
        i2,
        vec![Interval::new(Bound::open(Expr::int(0)), Bound::open(Expr::int(1))).unwrap()]
    );

    // 3. log_2(x+1) > log_{x+1}(16)  =>  (-3/4, 0) U (3, +inf)
    let (_, i3) = solve_intervals("{log({x+1},{2})>log({16},{x+1})}");
    assert_eq!(
        i3,
        vec![
            Interval::new(Bound::open(Expr::rat(-3, 4)), Bound::open(Expr::int(0))).unwrap(),
            Interval::new(Bound::open(Expr::int(3)), Bound::pos_inf()).unwrap(),
        ]
    );

    // 4. log_{x-1}(x+2) >= log_{x-1}(2*x-3)  =>  (3/2, 2) U [5, +inf)
    // Domain: x > 1, x != 2, x > -2, x > 3/2 => x > 3/2, x != 2.
    // Sign: (x-2)*((x+2) - (2x-3)) = (x-2)*(5-x) >= 0 => (2, 5]!! Wait: check at x = 3:
    // log_2(5) >= log_2(3) TRUE! At x = 7/4: base = 3/4 < 1, arg_l = 15/4 > arg_r = 1/2 => log_{3/4}(15/4) < log_{3/4}(1/2) FALSE!
    let (_, i4) = solve_intervals("{log({x+2},{x-1})>=log({2*x-3},{x-1})}");
    assert_eq!(
        i4,
        vec![Interval::new(Bound::open(Expr::int(2)), Bound::closed(Expr::int(5))).unwrap()]
    );

    // 5. log_x(2x - 1) >= 1  =>  (1/2, 1) U (1, +inf)
    let (_, i5) = solve_intervals("{log({2*x-1},{x})>=1}");
    assert_eq!(
        i5,
        vec![
            Interval::new(Bound::open(Expr::rat(1, 2)), Bound::open(Expr::int(1))).unwrap(),
            Interval::new(Bound::open(Expr::int(1)), Bound::pos_inf()).unwrap(),
        ]
    );
}

#[test]
fn adversarial_forged_interval_or_dropped_guard_is_rejected() {
    let (mut sol, _) = solve_intervals("{log({x-1},{x-3})<2}");

    // 1. Forge closed endpoint at x = 4 (excluded base = 1 pole!)
    let mut bad_end = sol.clone();
    bad_end.answer = Answer::IntervalSet {
        var: math_core::ast::SymbolId::new("x"),
        intervals: vec![
            Interval::new(Bound::open(Expr::int(3)), Bound::closed(Expr::int(4))).unwrap(),
            Interval::new(Bound::open(Expr::int(5)), Bound::pos_inf()).unwrap(),
        ],
    };
    assert!(
        !verify(&bad_end).passed(),
        "forged closed endpoint at base=1 pole must be rejected"
    );

    // 2. Drop all domain guards from active domain -> rejected by independent verifier
    sol.domain.constraints.clear();
    assert!(
        !verify(&sol).passed(),
        "dropped domain guards on variable-base log inequality must be rejected"
    );
}
