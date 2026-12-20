//! End-to-end verification of fractional-power equations `a * P(x)^(m/n) + c = 0` (`m >= 2`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Confidence, Expr, FuncKind, Opts};
use math_core::{parse_protocol, solve, to_expr, verify};

fn sqrt(e: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![e])
}

fn solve_roots(input: &str) -> Vec<Expr> {
    let parsed = parse_protocol(input).unwrap();
    let sol = solve(&to_expr(&parsed).unwrap(), &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    match sol.answer {
        Answer::RootSet { roots, .. } => {
            let mut out: Vec<Expr> = roots.into_iter().map(|r| r.expr).collect();
            out.sort();
            out
        }
        other => panic!("{input}: expected RootSet, got {other:?}"),
    }
}

fn assert_roots(input: &str, expected: Vec<Expr>) {
    let mut exp = expected;
    exp.sort();
    assert_eq!(solve_roots(input), exp, "{input}");
}

#[test]
fn quadratic_and_higher_power_fractional_exponent_equations_verify() {
    // x^(2/5) = 2  =>  x = +-4*sqrt(2)
    assert_roots(
        "{x^(frac({2},{5}))=2}",
        vec![
            Expr::mul(vec![Expr::int(-4), sqrt(Expr::int(2))]),
            Expr::mul(vec![Expr::int(4), sqrt(Expr::int(2))]),
        ],
    );

    // (2x - 1)^(2/3) = 3  =>  x = 1/2 +- (3/2)*sqrt(3)
    let p_root = Expr::add(vec![
        Expr::rat(1, 2),
        Expr::mul(vec![Expr::rat(3, 2), sqrt(Expr::int(3))]),
    ]);
    let m_root = Expr::add(vec![
        Expr::rat(1, 2),
        Expr::mul(vec![Expr::rat(-3, 2), sqrt(Expr::int(3))]),
    ]);
    assert_roots("{(2*x-1)^(frac({2},{3}))=3}", vec![p_root, m_root]);

    // (3 - 2x^3)^(2/3) = 9  =>  x = -root(3, 12), x = root(3, 15)
    assert_roots(
        "{(3-2*x^3)^(frac({2},{3}))=9}",
        vec![
            Expr::mul(vec![Expr::int(-1), Expr::root(Expr::int(3), Expr::int(12))]),
            Expr::root(Expr::int(3), Expr::int(15)),
        ],
    );

    // x^(3/2) = 8  =>  x = 4 (even denom domain x >= 0)
    assert_roots("{x^(frac({3},{2}))=8}", vec![Expr::int(4)]);

    // (x - 1)^(3/4) = 8  =>  x = 17
    assert_roots("{(x-1)^(frac({3},{4}))=8}", vec![Expr::int(17)]);

    // (x^2 - 1)^(2/3) = 4  =>  (x^2 - 1)^2 = 64 => x^2 = 9 (t = -7 rejected) => x = +-3
    assert_roots(
        "{(x^2-1)^(frac({2},{3}))=4}",
        vec![Expr::int(-3), Expr::int(3)],
    );
}

#[test]
fn fractional_power_no_solution_and_forged_root_rejection() {
    // (2 - 3x)^(4/7) = -1  =>  NoSolution
    let parsed = parse_protocol("{(2-3*x)^(frac({4},{7}))=-1}").unwrap();
    let sol = solve(&to_expr(&parsed).unwrap(), &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert_eq!(
        sol.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );

    // Adversarial: dropping one of the two roots on x^(2/5) = 2 must fail verify()
    let parsed2 = parse_protocol("{x^(frac({2},{5}))=2}").unwrap();
    let mut forged = solve(&to_expr(&parsed2).unwrap(), &Opts::default()).unwrap();
    if let Answer::RootSet { ref mut roots, .. } = forged.answer {
        roots.pop();
    }
    assert!(
        !verify(&forged).passed(),
        "incomplete root set for x^(2/5) = 2 must be rejected"
    );
}
