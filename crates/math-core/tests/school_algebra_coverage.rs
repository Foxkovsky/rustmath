//! Verified regression tests for school-algebra textbook coverage families:
//! negative integer powers, general single-`Abs` equations, refuted negative-RHS
//! radical equations, affine radical inequalities, and rational-times-sqrt inequalities.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, MethodId, Opts, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn solve_verified(proto: &str, target: Option<&str>) -> math_core::ast::Solution {
    let ast = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    let expr = to_expr(&ast).unwrap_or_else(|e| panic!("to_expr failed for {proto}: {e:?}"));
    let opts = match target {
        Some(v) => Opts::new().with_target_var(SymbolId::new(v)),
        None => Opts::new(),
    };
    let sol = solve(&expr, &opts).unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let report = verify::verify(&sol);
    assert!(report.passed(), "verify failed for {proto}: {report:?}");
    sol
}

#[test]
fn negative_integer_power_equations_and_monomial_products_solve_and_verify() {
    for (proto, target) in [
        ("{a^10*a^(-2)*a^(-3)}", None),
        ("{=({(-x)^(-1)},{frac({2},{3})})}", Some("x")),
        ("{=({(2*x+1)^(-1)},{frac({4},{5})})}", Some("x")),
        ("{=({(3*x^(-1)+2)^(-1)},{frac({3},{7})})}", Some("x")),
        ("{=({(3*x-1)^(-2)},{(frac({25},{4}))^(-1)})}", Some("x")),
        ("{=({(17-(5*x)^(-2))^(-1)},{1})}", Some("x")),
    ] {
        let _ = solve_verified(proto, target);
    }
}

#[test]
fn general_single_abs_polynomial_and_rational_equations_solve_and_verify() {
    let s1 = solve_verified("{=({x^2*abs({x-3})},{6*x-8})}", Some("x"));
    assert_eq!(s1.method, MethodId::AbsoluteEqSplit);
    assert!(matches!(s1.answer, Answer::RootSet { ref roots, .. } if roots.len() == 2));

    for proto in [
        "{=({x^3+8},{3*x*abs({x+2})})}",
        "{=({x*abs({x^2-6})},{3*x^2-8})}",
        "{=({4*x^2+frac({x},{abs({x})})},{0})}",
        "{=({x^2-frac({4*abs({x})},{x})},{0})}",
        "{=({x^2-frac({3*x^2},{abs({x})})},{0})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert_eq!(sol.method, MethodId::AbsoluteEqSplit);
        assert!(matches!(sol.answer, Answer::RootSet { ref roots, .. } if !roots.is_empty()));
    }
}

#[test]
fn radical_equations_with_negative_surd_rhs_refute_cleanly() {
    for proto in [
        "{=({root2({x})},{1-root2({2})})}",
        "{=({root2({x-3})},{root2({2})-root2({5})})}",
        "{=({root2({5-x})},{4*root2({3})-7})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert!(matches!(sol.answer, Answer::NoSolution { .. }));
    }
}

#[test]
fn affine_radical_and_rational_times_sqrt_inequalities_solve_and_verify() {
    for proto in [
        "{>=({2*root2({5*x-3})},{3})}",
        "{>({5-2*root2({4*x+1})},{0})}",
        "{<({frac({x-7},{root2({4*x^2-19*x+12})})},{0})}",
        "{>({frac({root2({17-15*x-2*x^2})},{x+3})},{0})}",
        "{>=({(x-2)*root2({x+1})},{0})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert_eq!(sol.method, MethodId::InequalityTranscendental);
        assert!(
            matches!(sol.answer, Answer::IntervalSet { ref intervals, .. } if !intervals.is_empty())
        );
    }
}
