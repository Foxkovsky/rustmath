//! Extended trigonometric inequality coverage (`cot`, double-angle, `|sin|`, `|cos|`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, MethodId, Opts, PeriodicInterval};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solve_periodic(input: &str) -> Vec<PeriodicInterval> {
    let parsed = parse_protocol(input).unwrap();
    let sol = solve(&to_expr(&parsed).unwrap(), &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.method, MethodId::TrigInequality, "{input}");
    match sol.answer {
        Answer::PeriodicIntervalSet { intervals, .. } => intervals,
        other => panic!("{input}: expected PeriodicIntervalSet, got {other:?}"),
    }
}

#[test]
fn cotangent_and_double_angle_trig_inequalities_solve_and_verify() {
    // cot(x) > 1  =>  (pi*k, pi/4 + pi*k)
    let cot_gt = solve_periodic("{cot({x})>1}");
    assert_eq!(cot_gt.len(), 1);
    assert!(!cot_gt[0].lower_closed && !cot_gt[0].upper_closed);

    // cot(x) <= -sqrt(3)  =>  [5*pi/6 + pi*k, pi + pi*k)
    let cot_le = solve_periodic("{cot({x})<=-root2({3})}");
    assert_eq!(cot_le.len(), 1);
    assert!(cot_le[0].lower_closed && !cot_le[0].upper_closed);

    // sin(x)*cos(x) > 1/4  =>  (pi/12 + pi*k, 5*pi/12 + pi*k)
    let prod = solve_periodic("{sin({x})*cos({x})>frac({1},{4})}");
    assert_eq!(prod.len(), 1);
    assert!(!prod[0].lower_closed && !prod[0].upper_closed);

    // cos(x)^2 - sin(x)^2 >= 1/2  =>  [-pi/6 + pi*k, pi/6 + pi*k]
    let diff_sq = solve_periodic("{cos({x})^2-sin({x})^2>=frac({1},{2})}");
    assert_eq!(diff_sq.len(), 1);
    assert!(diff_sq[0].lower_closed && diff_sq[0].upper_closed);
}

#[test]
fn abs_sine_and_cosine_inequalities_solve_and_verify() {
    // |sin(x)| < 1/2  =>  (-pi/6 + pi*k, pi/6 + pi*k)
    let s_lt = solve_periodic("{abs({sin({x})})<frac({1},{2})}");
    assert_eq!(s_lt.len(), 1);
    assert!(!s_lt[0].lower_closed && !s_lt[0].upper_closed);

    // |sin(x)| >= sqrt(3)/2  =>  [pi/3 + pi*k, 2*pi/3 + pi*k]
    let s_ge = solve_periodic("{abs({sin({x})})>=frac({root2({3})},{2})}");
    assert_eq!(s_ge.len(), 1);
    assert!(s_ge[0].lower_closed && s_ge[0].upper_closed);

    // |cos(x)| <= sqrt(2)/2  =>  [pi/4 + pi*k, 3*pi/4 + pi*k]
    let c_le = solve_periodic("{abs({cos({x})})<=frac({root2({2})},{2})}");
    assert_eq!(c_le.len(), 1);
    assert!(c_le[0].lower_closed && c_le[0].upper_closed);

    // |cos(2x)| > 1/2  =>  (-pi/6 + pi/2*k, pi/6 + pi/2*k)
    let c2_gt = solve_periodic("{abs({cos({2*x})})>frac({1},{2})}");
    assert_eq!(c2_gt.len(), 1);
    assert!(!c2_gt[0].lower_closed && !c2_gt[0].upper_closed);
}
