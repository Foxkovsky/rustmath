//! End-to-end verification of `P(x)*sqrt(Q(x)) = 0` and scaled nth-root equations.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, MethodId, Opts};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solve_roots(input: &str) -> Vec<Expr> {
    let expr = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let sol = solve(&expr, &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    assert_eq!(sol.method, MethodId::RadicalEqIsolateSquare, "{input}");
    match sol.answer {
        Answer::RootSet { roots, .. } => roots.into_iter().map(|r| r.expr).collect(),
        other => panic!("{input}: expected RootSet, got {other:?}"),
    }
}

#[test]
fn polynomial_times_sqrt_filters_roots_outside_radicand_domain() {
    // (3x + 5) * sqrt(5x^2 + 22x - 15) = 0:
    // Q(x) = (5x - 3)(x + 5) >= 0 on (-inf, -5] U [3/5, +inf); x = -5/3 is extraneous!
    assert_eq!(
        solve_roots("{(3*x+5)*root2({5*x^2+22*x-15})=0}"),
        vec![Expr::int(-5), Expr::rat(3, 5)]
    );

    // (2x + 3) * sqrt(23x - 14 - 3x^2) = 0:
    // Q(x) = -(3x - 2)(x - 7) >= 0 on [2/3, 7]; x = -3/2 is extraneous!
    assert_eq!(
        solve_roots("{(2*x+3)*root2({23*x-14-3*x^2})=0}"),
        vec![Expr::int(7), Expr::rat(2, 3)]
    );

    // (x^2 - 4) * sqrt(x - 1) = 0: x = -2 extraneous, x = 1 and x = 2 kept.
    assert_eq!(
        solve_roots("{(x^2-4)*root2({x-1})=0}"),
        vec![Expr::int(1), Expr::int(2)]
    );

    // (x - 3) * sqrt(1 - x) = 0: x = 3 extraneous, only x = 1 kept.
    assert_eq!(solve_roots("{(x-3)*root2({1-x})=0}"), vec![Expr::int(1)]);
}

#[test]
fn scaled_nth_root_equations_isolate_and_verify() {
    // 2 * root(6, 5x + 2) - 1 = 0  =>  5x + 2 = 1/64  =>  x = -127/320
    assert_eq!(
        solve_roots("{2*root({6},{5*x+2})-1=0}"),
        vec![Expr::rat(-127, 320)]
    );

    // 3 * root(3, x + 1) - 6 = 0  =>  x + 1 = 8  =>  x = 7
    assert_eq!(solve_roots("{3*root({3},{x+1})-6=0}"), vec![Expr::int(7)]);
}

#[test]
fn verifier_rejects_extraneous_factor_root_on_product_sqrt() {
    let expr = to_expr(&parse_protocol("{(x-3)*root2({1-x})=0}").unwrap()).unwrap();
    let mut forged = solve(&expr, &Opts::default()).unwrap();
    if let Answer::RootSet { ref mut roots, .. } = forged.answer {
        let mut extra = roots[0].clone();
        extra.expr = Expr::int(3);
        roots.push(extra);
    }
    assert!(!verify(&forged).passed());
}
