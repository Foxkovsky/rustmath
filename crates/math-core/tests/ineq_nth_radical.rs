//! End-to-end verification of odd and even nth-root radical inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Bound, Confidence, Expr, Interval, MethodId, Opts};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solve_proved(input: &str) -> Vec<Interval> {
    let parsed = parse_protocol(input).unwrap();
    let expr = to_expr(&parsed).unwrap();
    let sol = solve(&expr, &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    assert_eq!(sol.method, MethodId::InequalityTranscendental, "{input}");
    match sol.answer {
        Answer::IntervalSet { intervals, .. } => intervals,
        other => panic!("{input}: expected IntervalSet, got {other:?}"),
    }
}

#[test]
fn odd_nth_root_inequalities_solve_over_all_reals_without_domain_clipping() {
    // root(3, x - 1) < 2  =>  x < 9
    assert_eq!(
        solve_proved("{root({3},{x-1})<2}"),
        vec![Interval::new(Bound::neg_inf(), Bound::open(Expr::int(9))).unwrap()]
    );
    // root(3, x + 1) >= 2  =>  x >= 7
    assert_eq!(
        solve_proved("{root({3},{x+1})>=2}"),
        vec![Interval::new(Bound::closed(Expr::int(7)), Bound::pos_inf()).unwrap()]
    );
    // root(3, x - 2) > -1  =>  x > 1 (negative RHS allowed for odd roots)
    assert_eq!(
        solve_proved("{root({3},{x-2})>-1}"),
        vec![Interval::new(Bound::open(Expr::int(1)), Bound::pos_inf()).unwrap()]
    );
    // Fractional exponent form (x - 1)^(1/3) < 2  =>  x < 9
    assert_eq!(
        solve_proved("{(x-1)^(frac({1},{3}))<2}"),
        vec![Interval::new(Bound::neg_inf(), Bound::open(Expr::int(9))).unwrap()]
    );
}

#[test]
fn even_nth_root_inequalities_enforce_nonnegative_radicand_domain() {
    // root(4, x - 2) >= 3  =>  x >= 83
    assert_eq!(
        solve_proved("{root({4},{x-2})>=3}"),
        vec![Interval::new(Bound::closed(Expr::int(83)), Bound::pos_inf()).unwrap()]
    );
    // root(4, x + 2) <= 3  =>  [-2, 79]
    assert_eq!(
        solve_proved("{root({4},{x+2})<=3}"),
        vec![Interval::new(Bound::closed(Expr::int(-2)), Bound::closed(Expr::int(79))).unwrap()]
    );
    // root(4, x + 1) >= -2  =>  [-1, +inf) (always holds on domain x >= -1)
    assert_eq!(
        solve_proved("{root({4},{x+1})>=-2}"),
        vec![Interval::new(Bound::closed(Expr::int(-1)), Bound::pos_inf()).unwrap()]
    );
    // root(4, x + 1) < -2  =>  NoSolution
    let empty_expr = to_expr(&parse_protocol("{root({4},{x+1})<-2}").unwrap()).unwrap();
    let empty_sol = solve(&empty_expr, &Opts::default()).unwrap();
    assert!(verify(&empty_sol).passed());
    assert_eq!(
        empty_sol.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real
        }
    );
}

#[test]
fn verifier_rejects_forged_intervals_on_odd_and_even_nth_root_inequalities() {
    // Forged clipped domain [1, 9) for root(3, x - 1) < 2 must be rejected.
    let odd_expr = to_expr(&parse_protocol("{root({3},{x-1})<2}").unwrap()).unwrap();
    let mut forged_odd = solve(&odd_expr, &Opts::default()).unwrap();
    if let Answer::IntervalSet {
        ref mut intervals, ..
    } = forged_odd.answer
    {
        *intervals =
            vec![Interval::new(Bound::closed(Expr::int(1)), Bound::open(Expr::int(9))).unwrap()];
    }
    assert!(!verify(&forged_odd).passed());

    // Forged missing domain (-inf, 79] for root(4, x + 2) <= 3 must be rejected.
    let even_expr = to_expr(&parse_protocol("{root({4},{x+2})<=3}").unwrap()).unwrap();
    let mut forged_even = solve(&even_expr, &Opts::default()).unwrap();
    if let Answer::IntervalSet {
        ref mut intervals, ..
    } = forged_even.answer
    {
        *intervals = vec![Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(79))).unwrap()];
    }
    assert!(!verify(&forged_even).passed());
}
