//! Regression & soundness tests for extended Laurent limits:
//! - higher-order `1^inf` limits at `±∞`,
//! - one-sided & two-sided exponential pole limits `c^(1/(a-x))`,
//! - log-difference infinity limits `x*(ln(x+a) - ln(x))`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, DivergenceKind, Expr, FuncKind, LimitDir, MathConst, SymbolId,
};
use math_core::verify::verify;
use math_core::{Opts, solve_with_report};

fn x() -> Expr {
    Expr::sym("x")
}

fn lim(body: Expr, point: Expr, dir: LimitDir) -> Expr {
    Expr::limit(body, Some(SymbolId::new("x")), point, dir)
}

fn div(num: Expr, den: Expr) -> Expr {
    Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))])
}

fn assert_all_proved(problem: &Expr, rep: &math_core::Report) {
    assert!(rep.passed(), "{problem}: {rep:?}");
    assert!(
        rep.step_reports
            .iter()
            .all(|s| s.confidence == Some(Confidence::Proved)),
        "{problem}: expected all Proved steps, got {rep:?}"
    );
}

fn solve_proved(problem: &Expr) -> Answer {
    let (sol, rep) = solve_with_report(problem, &Opts::new()).unwrap();
    assert_all_proved(problem, &rep);
    sol.answer
}

#[test]
fn higher_order_one_to_infinity_limits_at_infinity_are_proved() {
    // lim_{x->+inf} ((x^2 + 5)/(x^2 - 5))^(x^2) = e^10
    let base = div(
        Expr::add(vec![Expr::pow(x(), Expr::int(2)), Expr::int(5)]),
        Expr::add(vec![Expr::pow(x(), Expr::int(2)), Expr::int(-5)]),
    );
    let p1 = lim(
        Expr::pow(base, Expr::pow(x(), Expr::int(2))),
        Expr::infinity(),
        LimitDir::Both,
    );
    assert_eq!(
        solve_proved(&p1),
        Answer::Expr(Expr::pow(Expr::constant(MathConst::E), Expr::int(10)))
    );

    // lim_{x->+inf} ((x^3 + 2)/(x^3 - 1))^(x^3) = e^3
    let base2 = div(
        Expr::add(vec![Expr::pow(x(), Expr::int(3)), Expr::int(2)]),
        Expr::add(vec![Expr::pow(x(), Expr::int(3)), Expr::int(-1)]),
    );
    let p2 = lim(
        Expr::pow(base2, Expr::pow(x(), Expr::int(3))),
        Expr::infinity(),
        LimitDir::Both,
    );
    assert_eq!(
        solve_proved(&p2),
        Answer::Expr(Expr::pow(Expr::constant(MathConst::E), Expr::int(3)))
    );

    // lim_{x->0} (cos x)^(1/sin x) = 1
    let p3 = lim(
        Expr::pow(
            Expr::func(FuncKind::Cos, vec![x()]),
            Expr::pow(Expr::func(FuncKind::Sin, vec![x()]), Expr::int(-1)),
        ),
        Expr::int(0),
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&p3), Answer::Expr(Expr::int(1)));

    // lim_{x->0} ln(cos x) / x^2 = -1/2
    let p4 = lim(
        div(
            Expr::ln(Expr::func(FuncKind::Cos, vec![x()])),
            Expr::pow(x(), Expr::int(2)),
        ),
        Expr::int(0),
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&p4), Answer::Expr(Expr::rat(-1, 2)));
}

#[test]
fn one_sided_and_two_sided_exponential_pole_limits_are_proved() {
    let body1 = Expr::pow(
        Expr::add(vec![Expr::int(2), x()]),
        Expr::pow(x(), Expr::int(-1)),
    );
    assert_eq!(
        solve_proved(&lim(body1.clone(), Expr::int(0), LimitDir::Right)),
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
    assert_eq!(
        solve_proved(&lim(body1.clone(), Expr::int(0), LimitDir::Left)),
        Answer::Expr(Expr::int(0))
    );
    assert_eq!(
        solve_proved(&lim(body1, Expr::int(0), LimitDir::Both)),
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        }
    );

    // lim_{x->2+-} 7^(1/(2-x))
    let body2 = Expr::pow(
        Expr::int(7),
        Expr::pow(
            Expr::add(vec![Expr::int(2), Expr::mul(vec![Expr::int(-1), x()])]),
            Expr::int(-1),
        ),
    );
    assert_eq!(
        solve_proved(&lim(body2.clone(), Expr::int(2), LimitDir::Right)),
        Answer::Expr(Expr::int(0))
    );
    assert_eq!(
        solve_proved(&lim(body2.clone(), Expr::int(2), LimitDir::Left)),
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
    assert_eq!(
        solve_proved(&lim(body2, Expr::int(2), LimitDir::Both)),
        Answer::Diverges {
            kind: DivergenceKind::DoesNotExist
        }
    );
}

#[test]
fn log_difference_limits_at_infinity_are_proved_and_forged_answers_rejected() {
    // lim_{x->+inf} x * (ln(2 + x) - ln(x)) = 2
    let body = Expr::mul(vec![
        x(),
        Expr::add(vec![
            Expr::ln(Expr::add(vec![Expr::int(2), x()])),
            Expr::mul(vec![Expr::int(-1), Expr::ln(x())]),
        ]),
    ]);
    let prob = lim(body, Expr::infinity(), LimitDir::Both);
    let (mut sol, rep) = solve_with_report(&prob, &Opts::new()).unwrap();
    assert_all_proved(&prob, &rep);
    assert_eq!(sol.answer, Answer::Expr(Expr::int(2)));
    assert!(
        sol.steps.len() >= 2,
        "expected algebraic combine + limit step"
    );

    // Adversarial: forging the limit value from 2 to 3 must fail verification.
    sol.answer = Answer::Expr(Expr::int(3));
    if let Some(last) = sol.steps.last_mut() {
        last.after = Expr::int(3);
    }
    let bad = verify(&sol);
    assert!(
        !bad.passed(),
        "forged log-difference limit must be rejected"
    );
}
