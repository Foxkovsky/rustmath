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

#[test]
fn exp_log_rational_product_quad_and_sum_inequalities_solve_and_verify() {
    for proto in [
        "{5^(2*x+1)>5^x+4}",
        "{25^x<6*5^x-5}",
        "{4^x-2^(2*(x-1))+8^(frac({2},{3})*(x-2))>52}",
        "{2^(x+2)-2^(x+3)-2^(x+4)>5^(x+1)-5^(x+2)}",
        "{x^2*3^x-3^(x+1)<=0}",
        "{((frac({3},{7}))^(frac({1},{x^2})))^(x^2-2*x)>=1}",
        "{(frac({2},{7}))^(3*(2*x-7))*12.25^(frac({4*x+1},{2}))>=1}",
        "{root2({0.8^(x*(x-3))})>0.64}",
        "{0.2^(frac({x^2+2},{x^2-1}))>25}",
        "{log({frac({3*x-5},{x+1})},{3})<=1}",
        "{log({frac({3*x-1},{x+2})},{frac({1},{3})})<1}",
        "{log({frac({2*x-8},{x-2})},{1.5})<0}",
        "{log({x+27},{\\pi})-log({16-2*x},{\\pi})<log({x},{\\pi})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert_eq!(sol.method, MethodId::InequalityTranscendental);
        assert!(
            matches!(sol.answer, Answer::IntervalSet { ref intervals, .. } if !intervals.is_empty())
        );
    }
}

#[test]
fn common_base_product_and_two_base_homogeneous_exp_equations_solve_and_verify() {
    for proto in [
        "{=({frac({1},{16*root2({2})})*0.125^x},{4^(frac({1-x},{2}))})}",
        "{=({2^(x^2-3)*5^(x^2-3)},{0.01*(10^(x-1))^3})}",
        "{=({0.6^x*(frac({25},{9}))^(x^2-12)},{(frac({27},{125}))^3})}",
        "{=({7^x*(root2({2}))^(2*x^2-6)-(frac({7},{4}))^x},{0})}",
        "{=({2^(x^2-1)-3^(x^2)},{3^(x^2-1)-2^(x^2+2)})}",
        "{=({5^(x+6)-3^(x+7)},{43*5^(x+4)-19*3^(x+5)})}",
        "{=({5^(2*x-1)+2^(2*x)-5^(2*x)+2^(2*x+2)},{0})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert!(matches!(sol.answer, Answer::RootSet { ref roots, .. } if !roots.is_empty()));
    }
}

#[test]
fn constant_surd_linear_and_scaled_rational_inequalities_solve_and_verify() {
    for proto in [
        "{(3-root2({10}))*(2*x-7)<0}",
        "{3*root2({11})*(5-2*x)>10*(5-2*x)}",
        "{frac({2*x-3},{4*root2({6})-10})>5+2*root2({6})}",
        "{(1-root2({2}))*(4-5*x)<=frac({root2({2})},{2+root2({2})})}",
        "{3*root2({2})-3>2*x*(1-root2({2}))}",
        "{(3*root2({10})-6*root2({3}))*x<5*(2*root2({3})-root2({10}))}",
        "{(1+x*root2({3}))*root2({2})<x+2*root2({3})}",
        "{root2({6})*(2-x)>5-2*x}",
        "{frac({2-root2({5})},{4-3*x})<=0}",
        "{frac({2*root2({2})-3},{4+5*x})<0}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert_eq!(sol.method, MethodId::InequalityTranscendental);
        assert!(
            matches!(sol.answer, Answer::IntervalSet { ref intervals, .. } if !intervals.is_empty())
        );
    }
}
