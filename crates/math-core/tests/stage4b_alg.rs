//! Stage 4B regression suite: rational-in-fractional-power equations (`u = x^(a/L)`)
//! and extended 2x2 nonlinear systems (cubic symmetric, biquadratic diff, monomial sum/diff).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Endpoint, Expr, FuncKind, Opts, RelOp, Solution};
use math_core::{solve, verify};

fn finite_root_count(ans: &Answer) -> Option<usize> {
    match ans {
        Answer::RootSet { roots, .. } => Some(roots.len()),
        Answer::IntervalSet { intervals, .. } => intervals
            .iter()
            .all(|iv| {
                iv.lower().is_inclusive()
                    && iv.upper().is_inclusive()
                    && matches!(
                        (iv.lower().endpoint(), iv.upper().endpoint()),
                        (Endpoint::Finite(lo), Endpoint::Finite(hi)) if lo == hi
                    )
            })
            .then_some(intervals.len()),
        _ => None,
    }
}

fn solve_verified(expr: &Expr) -> Solution {
    let sol = solve(expr, &Opts::new()).unwrap_or_else(|e| panic!("failed on {expr}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verification failed on {expr}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    sol
}

fn root(n: i64, e: Expr) -> Expr {
    Expr::func(FuncKind::Root, vec![Expr::int(n), e])
}

fn sqrt(e: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![e])
}

#[test]
fn fractional_power_substitution_nested_and_cube() {
    let x = Expr::sym("x");

    // sk_2_054: sqrt(x * root(5, x)) - root(5, x * sqrt(x)) = 56  => x = 1024
    let e1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            sqrt(Expr::mul(vec![x.clone(), root(5, x.clone())])),
            Expr::mul(vec![
                Expr::int(-1),
                root(5, Expr::mul(vec![x.clone(), sqrt(x.clone())])),
            ]),
        ]),
        Expr::int(56),
    );
    let s1 = solve_verified(&e1);
    assert_eq!(finite_root_count(&s1.answer), Some(1));

    // sk_2_055: 3*root(3, x) - 5*root(3, x^(-1)) = 2*x^(-1)  => x = +-2*sqrt(2)
    let e2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::mul(vec![Expr::int(3), root(3, x.clone())]),
            Expr::mul(vec![
                Expr::int(-5),
                root(3, Expr::pow(x.clone(), Expr::int(-1))),
            ]),
        ]),
        Expr::mul(vec![Expr::int(2), Expr::pow(x, Expr::int(-1))]),
    );
    let s2 = solve_verified(&e2);
    assert_eq!(finite_root_count(&s2.answer), Some(2));
}

#[test]
fn fractional_power_substitution_rational() {
    let x = Expr::sym("x");

    // sk_2_056: x*root(3, x) - 4*root(3, x^2) + 4 = 0  => x = +-2*sqrt(2)
    let e3 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::mul(vec![x.clone(), root(3, x.clone())]),
            Expr::mul(vec![
                Expr::int(-4),
                root(3, Expr::pow(x.clone(), Expr::int(2))),
            ]),
            Expr::int(4),
        ]),
        Expr::int(0),
    );
    let s3 = solve_verified(&e3);
    assert_eq!(finite_root_count(&s3.answer), Some(2));

    // gal_11_51_b: 1/(root(4,x)+2) + 1/(sqrt(x)-2*root(4,x)) = 8/(root(4,x^3)-4*root(4,x)) => x = 81
    let r4 = root(4, x.clone());
    let e4 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::pow(Expr::add(vec![r4.clone(), Expr::int(2)]), Expr::int(-1)),
            Expr::pow(
                Expr::add(vec![
                    sqrt(x.clone()),
                    Expr::mul(vec![Expr::int(-2), r4.clone()]),
                ]),
                Expr::int(-1),
            ),
        ]),
        Expr::mul(vec![
            Expr::int(8),
            Expr::pow(
                Expr::add(vec![
                    root(4, Expr::pow(x, Expr::int(3))),
                    Expr::mul(vec![Expr::int(-4), r4]),
                ]),
                Expr::int(-1),
            ),
        ]),
    );
    let s4 = solve_verified(&e4);
    assert_eq!(finite_root_count(&s4.answer), Some(1));
}

#[test]
fn extended_nonlinear_2x2_biquad_and_cubic() {
    let x = Expr::sym("x");
    let y = Expr::sym("y");
    let p = |e: &Expr, k: i64| Expr::pow(e.clone(), Expr::int(k));

    // sk_2_074: x^4 - y^4 = 15, x^3*y - x*y^3 = 6  => (2, 1), (-2, -1)
    let sys1 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![p(&x, 4), Expr::mul(vec![Expr::int(-1), p(&y, 4)])]),
            Expr::int(15),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![p(&x, 3), y.clone()]),
                Expr::mul(vec![Expr::int(-1), x.clone(), p(&y, 3)]),
            ]),
            Expr::int(6),
        ),
    ]);
    let r1 = solve_verified(&sys1);
    assert!(matches!(r1.answer, Answer::SolutionTuples { ref tuples, .. } if tuples.len() == 2));

    // sk_2_075: x^3 + y^3 = 7, x*y*(x + y) = -2  => (2, -1), (-1, 2)
    let sys2 = Expr::system(vec![
        Expr::rel(RelOp::Eq, Expr::add(vec![p(&x, 3), p(&y, 3)]), Expr::int(7)),
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![x.clone(), y.clone(), Expr::add(vec![x, y])]),
            Expr::int(-2),
        ),
    ]);
    let r2 = solve_verified(&sys2);
    assert!(matches!(r2.answer, Answer::SolutionTuples { ref tuples, .. } if tuples.len() == 2));
    let mut forged = r2.clone();
    if let Answer::SolutionTuples { ref mut tuples, .. } = forged.answer {
        tuples.pop();
    }
    assert!(!verify(&forged).passed(), "incomplete tuple set must fail");
}

#[test]
fn extended_nonlinear_2x2_monomial_sum_diff() {
    let x = Expr::sym("x");
    let y = Expr::sym("y");
    let p = |e: &Expr, k: i64| Expr::pow(e.clone(), Expr::int(k));

    // sk_2_076: x^2*y^3 + x^3*y^2 = 12, x^2*y^3 - x^3*y^2 = 4  => (1, 2)
    let m1 = Expr::mul(vec![p(&x, 2), p(&y, 3)]);
    let m2 = Expr::mul(vec![p(&x, 3), p(&y, 2)]);
    let sys3 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![m1.clone(), m2.clone()]),
            Expr::int(12),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![m1, Expr::mul(vec![Expr::int(-1), m2])]),
            Expr::int(4),
        ),
    ]);
    let r3 = solve_verified(&sys3);
    assert!(matches!(r3.answer, Answer::SolutionTuples { ref tuples, .. } if tuples.len() == 1));
}
