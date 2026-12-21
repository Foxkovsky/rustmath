//! Stage 4A regression suite: factored quadratic parametric inequalities,
//! same-direction parametric ray systems, `root_n(A) op root_n(B)`,
//! signed three-sqrt inequalities, and `sqrt(c + d*|px + q|) op k`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, FuncKind, Opts, RelOp, Solution, SymbolId};
use math_core::{solve, verify};

fn solve_verified(expr: &Expr, opts: &Opts) -> Solution {
    let sol = solve(expr, opts).unwrap_or_else(|e| panic!("failed on {expr}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verification failed on {expr}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    sol
}

fn sqrt(e: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![e])
}

fn abs(e: Expr) -> Expr {
    Expr::func(FuncKind::Abs, vec![e])
}

#[test]
fn factored_quadratic_parametric_inequalities() {
    let x = Expr::sym("x");
    let a = Expr::sym("a");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));

    // gal_6_199_a: x^2 - a*x < 0
    let e1 = Expr::rel(
        RelOp::Lt,
        Expr::add(vec![
            Expr::pow(x.clone(), Expr::int(2)),
            Expr::mul(vec![Expr::int(-1), a.clone(), x.clone()]),
        ]),
        Expr::int(0),
    );
    let s1 = solve_verified(&e1, &opts);
    assert!(matches!(s1.answer, Answer::Conditional { ref branches } if branches.len() == 3));

    // x^2 - (a + 1)*x + a <= 0 (roots 1 and a)
    let e2 = Expr::rel(
        RelOp::Le,
        Expr::add(vec![
            Expr::pow(x.clone(), Expr::int(2)),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::add(vec![a.clone(), Expr::int(1)]),
                x,
            ]),
            a,
        ]),
        Expr::int(0),
    );
    let s2 = solve_verified(&e2, &opts);
    assert!(matches!(s2.answer, Answer::Conditional { ref branches } if branches.len() == 3));
}

#[test]
fn same_direction_parametric_ray_systems() {
    let x = Expr::sym("x");
    let a = Expr::sym("a");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));

    // { x > 3, x > a }
    let s1 = Expr::system(vec![
        Expr::rel(RelOp::Gt, x.clone(), Expr::int(3)),
        Expr::rel(RelOp::Gt, x.clone(), a.clone()),
    ]);
    let r1 = solve_verified(&s1, &opts);
    assert!(matches!(r1.answer, Answer::Conditional { ref branches } if branches.len() == 3));

    // { x <= 5, x < a }
    let s2 = Expr::system(vec![
        Expr::rel(RelOp::Le, x.clone(), Expr::int(5)),
        Expr::rel(RelOp::Lt, x.clone(), a.clone()),
    ]);
    let r2 = solve_verified(&s2, &opts);
    assert!(matches!(r2.answer, Answer::Conditional { ref branches } if branches.len() == 3));

    // { x >= 2, x > a }
    let s3 = Expr::system(vec![
        Expr::rel(RelOp::Ge, x.clone(), Expr::int(2)),
        Expr::rel(RelOp::Gt, x, a),
    ]);
    let r3 = solve_verified(&s3, &opts);
    assert!(matches!(r3.answer, Answer::Conditional { ref branches } if branches.len() == 3));
}

fn lin(a: i64, b: i64) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![Expr::int(a), Expr::sym("x")]),
        Expr::int(b),
    ])
}

#[test]
fn radical_pair_inequalities() {
    let x = Expr::sym("x");
    let opts = Opts::new();
    let cases = vec![
        // gal_11_149_a: sqrt(5x + 7) < sqrt(2 - 3x)
        Expr::rel(RelOp::Lt, sqrt(lin(5, 7)), sqrt(lin(-3, 2))),
        // gal_11_149_b: sqrt(3 - 7x) >= sqrt(6x - 8)
        Expr::rel(RelOp::Ge, sqrt(lin(-7, 3)), sqrt(lin(6, -8))),
        // gal_11_149_v: sqrt(x^2 - 3) >= sqrt(4x - 6)
        Expr::rel(
            RelOp::Ge,
            sqrt(Expr::add(vec![
                Expr::pow(x.clone(), Expr::int(2)),
                Expr::int(-3),
            ])),
            sqrt(lin(4, -6)),
        ),
        // gal_11_149_g: sqrt(4x + 7) < sqrt(x^2 - 2x)
        Expr::rel(
            RelOp::Lt,
            sqrt(lin(4, 7)),
            sqrt(Expr::add(vec![
                Expr::pow(x.clone(), Expr::int(2)),
                Expr::mul(vec![Expr::int(-2), x]),
            ])),
        ),
    ];
    for (idx, c) in cases.into_iter().enumerate() {
        let sol = solve_verified(&c, &opts);
        if idx == 1 {
            assert!(matches!(sol.answer, Answer::NoSolution { .. }));
        } else {
            assert!(matches!(sol.answer, Answer::IntervalSet { .. }));
            let mut forged = sol.clone();
            forged.answer = Answer::NoSolution {
                base_set: math_core::ast::BaseSet::Real,
            };
            assert!(!verify(&forged).passed(), "forged empty answer must fail");
        }
    }
}

#[test]
fn signed_three_sqrt_inequality() {
    let x = Expr::sym("x");
    // sk_8_140: sqrt(x + 3) + sqrt(x - 2) - sqrt(2x + 4) > 0
    let expr = Expr::rel(
        RelOp::Gt,
        Expr::add(vec![
            sqrt(Expr::add(vec![x.clone(), Expr::int(3)])),
            sqrt(Expr::add(vec![x.clone(), Expr::int(-2)])),
            Expr::mul(vec![
                Expr::int(-1),
                sqrt(Expr::add(vec![
                    Expr::mul(vec![Expr::int(2), x]),
                    Expr::int(4),
                ])),
            ]),
        ]),
        Expr::int(0),
    );
    let sol = solve_verified(&expr, &Opts::new());
    assert!(matches!(sol.answer, Answer::IntervalSet { .. }));
}

#[test]
fn sqrt_of_linear_abs_inequalities() {
    let x = Expr::sym("x");
    let opts = Opts::new();
    let rad = Expr::add(vec![
        Expr::int(5),
        Expr::mul(vec![
            Expr::int(-1),
            abs(Expr::add(vec![
                Expr::mul(vec![Expr::int(2), x]),
                Expr::int(-1),
            ])),
        ]),
    ]);
    // gal_11_146_v: sqrt(5 - |2x - 1|) > 2 -> (0, 1)
    let s1 = solve_verified(
        &Expr::rel(RelOp::Gt, sqrt(rad.clone()), Expr::int(2)),
        &opts,
    );
    assert!(matches!(s1.answer, Answer::IntervalSet { ref intervals, .. } if intervals.len() == 1));
    // gal_11_146_g: sqrt(5 - |2x - 1|) < 2 -> [-2, 0) U (1, 3]
    let s2 = solve_verified(
        &Expr::rel(RelOp::Lt, sqrt(rad.clone()), Expr::int(2)),
        &opts,
    );
    assert!(matches!(s2.answer, Answer::IntervalSet { ref intervals, .. } if intervals.len() == 2));
    // Empty case: sqrt(5 - |2x - 1|) > 3 -> NoSolution
    let s3 = solve_verified(&Expr::rel(RelOp::Gt, sqrt(rad), Expr::int(3)), &opts);
    assert!(matches!(s3.answer, Answer::NoSolution { .. }));
}
