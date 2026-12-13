//! Power and log/exp canonical identities split from `canon_powers_logs`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Constraint, Expr, FuncKind, MathConst, Opts};
use math_core::canon::canon;
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}

fn rat(num: i64, den: i64) -> Expr {
    Expr::rat(num, den)
}

fn sym(name: &str) -> Expr {
    Expr::sym(name)
}

fn e() -> Expr {
    Expr::constant(MathConst::E)
}

fn ln(value: Expr) -> Expr {
    Expr::ln(value)
}

fn log10(value: Expr) -> Expr {
    Expr::log10(value)
}

fn log(arg: Expr, base: Expr) -> Expr {
    Expr::log(arg, base)
}

fn abs(value: Expr) -> Expr {
    Expr::func(FuncKind::Abs, vec![value])
}

fn power(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}

fn sum(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}

fn product(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}

fn check(input: Expr, expected: Expr) {
    let output = canon(&input).unwrap();
    assert_eq!(output, expected, "input: {input:?}");
    assert_eq!(
        canon(&output).unwrap(),
        output,
        "not idempotent: {output:?}"
    );
}

#[test]
fn power_and_log_canonical_identities() {
    check(power(sym("x"), i(0)), i(1));
    check(
        power(power(sym("a"), sym("a")), i(2)),
        power(sym("a"), product(vec![i(2), sym("a")])),
    );
    check(
        product(vec![power(sym("a"), sym("a")), power(sym("a"), sym("a"))]),
        power(sym("a"), product(vec![i(2), sym("a")])),
    );
    check(power(power(i(2), rat(1, 3)), i(3)), i(2));
    check(product(vec![power(sym("x"), rat(1, 2)); 2]), sym("x"));
    check(power(i(10), log10(i(7))), i(7));
    check(power(i(2), log(i(3), i(2))), i(3));
    check(power(i(1), sym("x")), i(1));
}

#[test]
fn exp_and_ln_canonical_identities() {
    check(power(e(), sum(vec![ln(i(2)), ln(i(3))])), i(6));
    check(power(e(), ln(sym("a"))), sym("a"));
    check(power(e(), product(vec![i(2), ln(i(3))])), i(9));
    check(power(e(), product(vec![i(-1), ln(i(5))])), rat(1, 5));
    check(
        ln(product(vec![
            power(e(), i(5)),
            power(power(e(), i(2)), i(-1)),
        ])),
        i(3),
    );
    check(ln(power(power(e(), i(3)), i(-1))), i(-3));
    check(
        ln(power(sym("a"), i(2))),
        product(vec![i(2), ln(abs(sym("a")))]),
    );
    check(
        ln(product(vec![sym("a"), sym("b")])),
        sum(vec![ln(sym("a")), ln(sym("b"))]),
    );
    check(
        ln(product(vec![sym("a"), power(sym("b"), i(-1))])),
        sum(vec![product(vec![i(-1), ln(sym("b"))]), ln(sym("a"))]),
    );
}

#[test]
fn exp_free_coefficient_log_power() {
    check(
        power(e(), product(vec![sym("x"), ln(i(2))])),
        power(i(2), sym("x")),
    );
    check(
        power(i(10), product(vec![sym("x"), log10(i(2))])),
        power(i(2), sym("x")),
    );
    let non_positive = power(e(), product(vec![sym("x"), ln(i(-2))]));
    assert_eq!(canon(&non_positive).unwrap(), non_positive);
    let symbolic = power(e(), product(vec![sym("x"), ln(sym("a"))]));
    assert_eq!(canon(&symbolic).unwrap(), symbolic);
}

#[test]
fn solve_simplifies_power_and_log_identities() {
    let cases = [
        ("{x^0}", "{1}"),
        ("{(a^a)^2}", "{a^(2*a)}"),
        ("{a^a*a^a}", "{a^(2*a)}"),
        ("{(2^frac({1},{3}))^3}", "{2}"),
        ("{x^frac({1},{2})*x^frac({1},{2})}", "{x}"),
        ("{10^log10({7})}", "{7}"),
        ("{2^log({3},{2})}", "{3}"),
        ("{\\e^(ln({2})+ln({3}))}", "{6}"),
        ("{\\e^(ln({a}))}", "{a}"),
        ("{exp({2*ln({3})})}", "{9}"),
        ("{exp({ln({2})+ln({5})-ln({10})})}", "{1}"),
        ("{exp({-ln({5})})}", "{frac({1},{5})}"),
        ("{ln({\\e^a})}", "{a}"),
        ("{ln({\\e})}", "{1}"),
        ("{ln({exp({5})/exp({2})})}", "{3}"),
        ("{ln({frac({1},{\\e^3})})}", "{-3}"),
        ("{ln({a^2})}", "{2*ln({abs({a})})}"),
        ("{ln({a*b})}", "{ln({a})+ln({b})}"),
        ("{ln({frac({a},{b})})}", "{ln({a})-ln({b})}"),
        ("{0^inf}", "{0}"),
        ("{1^x}", "{1}"),
    ];
    for (input, expected) in cases {
        let expr = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
        let solution = solve(&expr, &Opts::new()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        let Answer::Expr(answer) = &solution.answer else {
            panic!("expected expression answer for {input}");
        };
        let expected =
            canon(&to_expr_for_solve(&parse_protocol(expected).unwrap()).unwrap()).unwrap();
        assert_eq!(answer, &expected, "{input}");
    }
}

#[test]
fn solve_records_power_and_log_domain_guards() {
    let cases = [
        ("{x^0}", Constraint::non_zero(sym("x"))),
        ("{a^a*a^a}", Constraint::positive(sym("a"))),
        (
            "{x^frac({1},{2})*x^frac({1},{2})}",
            Constraint::non_negative(sym("x")),
        ),
        ("{ln({a*b})}", Constraint::positive(sym("a"))),
        ("{ln({a*b})}", Constraint::positive(sym("b"))),
    ];
    for (input, guard) in cases {
        let expr = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
        let solution = solve(&expr, &Opts::new()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        assert!(
            solution.domain.constraints.contains(&guard),
            "{input} missing {guard:?}"
        );
    }
}
