//! Exact logarithmic inequalities on the original real domain.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Bound, Confidence, Expr, Interval, Obligation, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr, verify};

fn checked(src: &str, expected: &[Interval]) -> Solution {
    let source = to_expr(&parse_protocol(src).unwrap()).unwrap();
    let sol = solve(&source, &Opts::default()).unwrap();
    assert!(verify(&sol).passed(), "{src}");
    assert_eq!(sol.confidence, Confidence::Proved, "{src}");
    let Answer::IntervalSet { intervals, .. } = &sol.answer else {
        panic!("{src}: {:?}", sol.answer)
    };
    assert_eq!(intervals, expected, "{src}");
    assert!(matches!(
        sol.steps.last().unwrap().obligation,
        Obligation::RealOrder(_)
    ));
    sol
}

fn open(n: i64) -> Bound {
    Bound::open(Expr::int(n))
}

#[test]
fn a_cancelled_logarithm_keeps_the_zero_of_the_divisor() {
    let expected = [
        Interval::new(open(1), open(2)).unwrap(),
        Interval::new(open(2), Bound::pos_inf()).unwrap(),
    ];
    for src in [
        "{frac({ln({x-1})},{ln({x-1})})>=1}",
        "{1<=frac({ln({x-1})},{ln({x-1})})}",
        "{1<frac({log({x-1},{2})},{log({x-1},{3})})}",
    ] {
        let mut sol = checked(src, &expected);
        let Answer::IntervalSet { intervals, .. } = &mut sol.answer else {
            panic!()
        };
        *intervals = vec![Interval::new(open(1), Bound::pos_inf()).unwrap()];
        assert!(!verify(&sol).passed(), "{src}");
        let mut missing = checked(src, &expected);
        missing.steps.last_mut().unwrap().detail = None;
        assert!(!verify(&missing).passed(), "{src}");
    }
}

#[test]
fn base_direction_and_argument_domains_constrain_each_comparison() {
    checked(
        "{log({2},{x})<log({2},{6-x})}",
        &[
            Interval::new(open(0), open(1)).unwrap(),
            Interval::new(open(3), open(5)).unwrap(),
        ],
    );
    checked(
        "{log({x},{2})<log({x+6},{4})}",
        &[Interval::new(open(0), open(3)).unwrap()],
    );
    checked(
        "{log({4},{root2({x})+1})>1}",
        &[Interval::new(open(0), open(9)).unwrap()],
    );
    checked(
        "{frac({log({root2({x})+3},{2})},{log({root2({x})+1},{2})})>=2}",
        &[Interval::new(open(0), Bound::closed(Expr::int(1))).unwrap()],
    );
}

#[test]
fn the_lift_is_bound_to_the_argument_and_the_threshold() {
    use math_core::ast::RealOrderProof;
    let direct = checked(
        "{log({root2({x})+1},{2})<1+log({3},{2})}",
        &[Interval::new(Bound::closed(Expr::int(0)), open(25)).unwrap()],
    );
    assert!(matches!(
        &direct.steps.last().unwrap().obligation,
        Obligation::RealOrder(cert) if matches!(cert.as_ref(), RealOrderProof::Direct(_))
    ));
    let original = checked(
        "{log({root2({x})+1},{root2({2})+root2({3})})<log({3},{root2({2})+root2({3})})+log({2},{root2({2})+root2({3})})}",
        &[Interval::new(Bound::closed(Expr::int(0)), open(25)).unwrap()],
    );
    let mut direct_lin = checked(
        "{log({2*x^2-x},{3})-1<=log({6*x-3},{3})-log({x},{3})^2}",
        &[Interval::new(Bound::open(Expr::rat(1, 2)), Bound::closed(Expr::int(3))).unwrap()],
    );
    let mut lifted = checked(
        "{root({3},{log({2*x-1},{frac({1},{3})})})<=1}",
        &[Interval::new(Bound::closed(Expr::rat(2, 3)), Bound::pos_inf()).unwrap()],
    );
    let step = original.steps.last().unwrap();
    let Obligation::RealOrder(cert) = &step.obligation else {
        panic!()
    };
    assert!(matches!(cert.as_ref(), RealOrderProof::LogLevel(_)));
    let last_lin = direct_lin.steps.last_mut().unwrap();
    assert!(matches!(
        &last_lin.obligation,
        Obligation::RealOrder(cert) if matches!(cert.as_ref(), RealOrderProof::Direct(_))
    ));
    last_lin.obligation = step.obligation.clone();
    assert!(!verify(&direct_lin).passed());

    let last = lifted.steps.last_mut().unwrap();
    let Obligation::RealOrder(cert) = &last.obligation else {
        panic!()
    };
    assert!(matches!(cert.as_ref(), RealOrderProof::Logarithm { .. }));
    last.obligation = step.obligation.clone();
    assert!(!verify(&lifted).passed());

    let mut direct_rad = checked(
        "{root2({1-log({x+2},{2})})<1+log({x+2},{2})}",
        &[Interval::new(open(-1), Bound::closed(Expr::int(0))).unwrap()],
    );
    let last_rad = direct_rad.steps.last_mut().unwrap();
    assert!(matches!(
        &last_rad.obligation,
        Obligation::RealOrder(cert) if matches!(cert.as_ref(), RealOrderProof::Direct(_))
    ));
    last_rad.obligation = step.obligation.clone();
    assert!(!verify(&direct_rad).passed());
}

#[test]
fn losing_a_logarithmic_divisor_cannot_produce_a_verified_trace() {
    let source = "{frac({ln({x-1})},{ln({x-1})})>=1}";
    let mut sol = checked(
        source,
        &[
            Interval::new(open(1), open(2)).unwrap(),
            Interval::new(open(2), Bound::pos_inf()).unwrap(),
        ],
    );
    sol.domain.constraints.clear();
    assert!(!verify(&sol).passed());
    sol.steps.last_mut().unwrap().obligation = Obligation::IntervalSignProof;
    let Answer::IntervalSet { intervals, .. } = &mut sol.answer else {
        panic!()
    };
    *intervals = vec![Interval::new(open(1), Bound::pos_inf()).unwrap()];
    assert!(!verify(&sol).passed());
}
