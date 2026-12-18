//! M4 fixed-point evaluator contract tests (moved from unit tests).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, FuncKind, MathConst, SymbolId};
use math_core::num::fixed_eval::{LIMIT, SCALE, eval};
use math_core::num::{Int, Rat};

fn var() -> SymbolId {
    SymbolId::new("x")
}

#[test]
fn arithmetic_is_exact() {
    let expr = Expr::add(vec![Expr::rat(1, 2), Expr::rat(1, 4)]);
    assert_eq!(eval(&expr, &var(), 0).unwrap(), 750_000);
}

#[test]
fn elementary_values_are_stable() {
    assert_eq!(eval(&Expr::int(0), &var(), 0).unwrap(), 0);
    let sin_zero = Expr::func(FuncKind::Sin, vec![Expr::int(0)]);
    assert_eq!(eval(&sin_zero, &var(), 0).unwrap(), 0);
    let cos_zero = Expr::func(FuncKind::Cos, vec![Expr::int(0)]);
    assert_eq!(eval(&cos_zero, &var(), 0).unwrap(), SCALE);
    let exp_zero = Expr::pow(Expr::constant(MathConst::E), Expr::int(0));
    assert_eq!(eval(&exp_zero, &var(), 0).unwrap(), SCALE);
    let ln_one = Expr::func(FuncKind::Ln, vec![Expr::int(1)]);
    assert_eq!(eval(&ln_one, &var(), 0).unwrap(), 0);
    let sqrt_four = Expr::func(FuncKind::Sqrt, vec![Expr::int(4)]);
    assert_eq!(eval(&sqrt_four, &var(), 0).unwrap(), 2 * SCALE);
}

#[test]
fn evaluator_is_deterministic() {
    let expr = Expr::sym("x");
    let first = eval(&expr, &var(), 123_456).unwrap();
    let second = eval(&expr, &var(), 123_456).unwrap();
    assert_eq!(first, second);
}

#[test]
fn division_by_zero_is_rejected() {
    let expr = Expr::mul(vec![Expr::int(1), Expr::pow(Expr::int(0), Expr::int(-1))]);
    assert!(eval(&expr, &var(), 0).is_err());
}

#[test]
fn clamps_large_values() {
    let expr = Expr::pow(Expr::int(10), Expr::int(30));
    assert_eq!(eval(&expr, &var(), 0).unwrap(), LIMIT);
}

#[test]
fn rational_scaling_round_trips() {
    let value = Rat::new(Int::from_i64(1), Int::from_i64(8)).unwrap();
    let expr = Expr::Rat(value);
    assert_eq!(eval(&expr, &var(), 0).unwrap(), 125_000);
}

#[test]
fn logarithm_preserves_scale_away_from_powers_of_two() {
    let ln = Expr::ln(Expr::sym("x"));
    for (x, expected) in [
        (500_000, -693_147),
        (750_000, -287_682),
        (1_500_000, 405_465),
        (3_000_000, 1_098_612),
    ] {
        assert!((eval(&ln, &var(), x).unwrap() - expected).abs() <= 8);
    }
    assert!(eval(&Expr::pow(Expr::int(0), Expr::int(0)), &var(), 0).is_err());
}

#[test]
fn fixed_roots_preserve_real_domains_and_signs() {
    let root = |n, x| {
        eval(
            &Expr::func(FuncKind::Root, vec![Expr::int(n), Expr::sym("x")]),
            &var(),
            x,
        )
    };
    assert_eq!(root(3, 0), Ok(0));
    assert!((root(3, -8 * SCALE).unwrap() + 2 * SCALE).abs() <= 8);
    assert!((root(4, 16 * SCALE).unwrap() - 2 * SCALE).abs() <= 8);
    assert!(root(4, -SCALE).is_err());
    assert!(root(0, SCALE).is_err());
}

#[test]
fn inverse_cotangent_uses_the_real_principal_branch() {
    let acot = Expr::func(FuncKind::Acot, vec![Expr::sym("x")]);
    for (x, y) in [
        (-SCALE, 2_356_194),
        (0, 1_570_796),
        (SCALE, 785_398),
        (3 * SCALE, 321_751),
    ] {
        assert!((eval(&acot, &var(), x).unwrap() - y).abs() <= 8);
    }
}
