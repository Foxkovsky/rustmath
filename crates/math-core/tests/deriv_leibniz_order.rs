//! Regression & soundness tests for higher-order General Leibniz and partial-fraction derivatives.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, FuncKind, MathConst, SymbolId, Unsupported};
use math_core::verify::verify;
use math_core::{Opts, solve_with_report};

fn x() -> Expr {
    Expr::sym("x")
}

fn deriv_n(body: Expr, order: u8) -> Expr {
    Expr::deriv(body, Some(SymbolId::new("x")), order)
}

fn assert_proved(problem: &Expr) -> math_core::ast::Solution {
    let (sol, rep) = solve_with_report(problem, &Opts::new()).unwrap();
    assert!(rep.passed(), "{problem}: {rep:?}");
    assert!(
        rep.step_reports
            .iter()
            .all(|s| s.confidence == Some(Confidence::Proved)),
        "{problem}: {rep:?}"
    );
    sol
}

fn assert_expr_equiv(actual: &Answer, expected: Expr) {
    let Answer::Expr(ans) = actual else {
        panic!("expected Expr answer, got {actual:?}");
    };
    let lhs = math_core::canon::canon(ans).unwrap();
    let rhs = math_core::canon::canon(&expected).unwrap();
    assert_eq!(lhs, rhs, "actual={ans}");
}

#[test]
fn leibniz_higher_order_poly_exp_and_hyperbolic_derivatives_are_proved() {
    // d^20/dx^20 ((x^2 - x) * e^x) = (x^2 + 39x + 360) * e^x
    let p1 = deriv_n(
        Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(x(), Expr::int(2)),
                Expr::mul(vec![Expr::int(-1), x()]),
            ]),
            Expr::pow(Expr::constant(MathConst::E), x()),
        ]),
        20,
    );
    let sol1 = assert_proved(&p1);
    assert_expr_equiv(
        &sol1.answer,
        Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(x(), Expr::int(2)),
                Expr::mul(vec![Expr::int(39), x()]),
                Expr::int(360),
            ]),
            Expr::pow(Expr::constant(MathConst::E), x()),
        ]),
    );

    // d^100/dx^100 (x * sinh(x)) = x*sinh(x) + 100*cosh(x)
    let p3 = deriv_n(
        Expr::mul(vec![x(), Expr::func(FuncKind::Sinh, vec![x()])]),
        100,
    );
    let sol3 = assert_proved(&p3);
    assert_expr_equiv(
        &sol3.answer,
        Expr::add(vec![
            Expr::mul(vec![x(), Expr::func(FuncKind::Sinh, vec![x()])]),
            Expr::mul(vec![Expr::int(100), Expr::func(FuncKind::Cosh, vec![x()])]),
        ]),
    );
}

#[test]
fn leibniz_higher_order_poly_trig_derivative_is_proved() {
    // d^15/dx^15 ((x^2 + x + 1) * sin(x))
    let p2 = deriv_n(
        Expr::mul(vec![
            Expr::add(vec![Expr::pow(x(), Expr::int(2)), x(), Expr::int(1)]),
            Expr::func(FuncKind::Sin, vec![x()]),
        ]),
        15,
    );
    let sol2 = assert_proved(&p2);
    assert_expr_equiv(
        &sol2.answer,
        Expr::add(vec![
            Expr::mul(vec![
                Expr::add(vec![
                    Expr::mul(vec![Expr::int(-1), Expr::pow(x(), Expr::int(2))]),
                    Expr::mul(vec![Expr::int(-1), x()]),
                    Expr::int(209),
                ]),
                Expr::func(FuncKind::Cos, vec![x()]),
            ]),
            Expr::mul(vec![
                Expr::add(vec![Expr::mul(vec![Expr::int(-30), x()]), Expr::int(-15)]),
                Expr::func(FuncKind::Sin, vec![x()]),
            ]),
        ]),
    );
}

#[test]
fn partial_fraction_50th_derivative_and_scaled_trig_are_proved_and_forged_rejected() {
    // d^50/dx^50 (1 / (x^2 - 3x + 2))
    let denom = Expr::add(vec![
        Expr::pow(x(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-3), x()]),
        Expr::int(2),
    ]);
    let p_pf = deriv_n(Expr::pow(denom, Expr::int(-1)), 50);
    let mut sol_pf = assert_proved(&p_pf);
    assert!(
        sol_pf.domain.constraints.len() >= 2,
        "expected non-zero pole guards: {:?}",
        sol_pf.domain
    );

    // Adversarial: forging the sign of the 50th derivative must fail verification.
    if let Answer::Expr(ref mut ans) = sol_pf.answer {
        *ans = Expr::mul(vec![Expr::int(-1), ans.clone()]);
        if let Some(last) = sol_pf.steps.last_mut() {
            last.after = ans.clone();
        }
    }
    assert!(!verify(&sol_pf).passed());

    // d^10/dx^10 (sin(2x + 1)) = -1024 * sin(2x + 1)
    let arg = Expr::add(vec![Expr::mul(vec![Expr::int(2), x()]), Expr::int(1)]);
    let p_sin = deriv_n(Expr::func(FuncKind::Sin, vec![arg.clone()]), 10);
    let sol_sin = assert_proved(&p_sin);
    assert_expr_equiv(
        &sol_sin.answer,
        Expr::mul(vec![Expr::int(-1024), Expr::func(FuncKind::Sin, vec![arg])]),
    );

    // Unsupported high-order derivative still fails closed on budget.
    let p_bad = deriv_n(Expr::func(FuncKind::Tan, vec![x()]), 50);
    assert_eq!(
        solve_with_report(&p_bad, &Opts::new()),
        Err(Unsupported::OutOfScope("deriv_order_budget"))
    );
}
