//! Verified regression tests for school-algebra textbook coverage families:
//! negative integer powers, general single-`Abs` equations, refuted negative-RHS
//! radical equations, affine radical & rational-sqrt inequalities, exp/log inequalities,
//! common-base exp equations, constant-surd inequalities, symbolic sums, and sequence limits.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, MethodId, Opts, SymbolId, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn expr(proto: &str) -> Expr {
    let ast = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    to_expr(&ast).unwrap_or_else(|e| panic!("to_expr failed for {proto}: {e:?}"))
}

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
        assert!(
            sol.steps.len() >= 2 || sol.steps.iter().any(|s| s.detail.is_some()),
            "missing walkthrough detail for {proto}"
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
        assert!(
            sol.steps.len() >= 2 || sol.steps.iter().any(|s| s.detail.is_some()),
            "missing walkthrough detail for {proto}"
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
        assert!(
            sol.steps.len() >= 2 || sol.steps.iter().any(|s| s.detail.is_some()),
            "missing walkthrough detail for {proto}"
        );
    }
}

#[test]
fn abs_no_solution_and_rational_sqrt_emit_verified_walkthrough_details() {
    for proto in [
        "{=({2*x^2+frac({x^2},{2*abs({x})})},{0})}",
        "{=({x^2-3*x+frac({3.5-x},{abs({x-3.5})})},{0})}",
        "{=({x^2+17},{9*x+4*abs({x-3})})}",
        "{>=({(x-3)*root2({x-5})},{0})}",
        "{<=({frac({3*x-1},{root2({1-x})})},{0})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert!(
            sol.steps.len() >= 2 || sol.steps.iter().any(|s| s.detail.is_some()),
            "missing walkthrough detail for {proto}"
        );
    }
}

#[test]
fn symbolic_telescoping_factorial_and_poly_geo_sums_solve_and_verify() {
    for proto in [
        "{sigma_def({n},{1},{m},{frac({1},{(5*n-3)*(5*n+2)})})}",
        "{sigma_def({n},{1},{k},{frac({1},{(6*n-1)*(6*n+5)})})}",
        "{sigma_def({k},{1},{n},{frac({1},{k*(k+1)*(k+2)})})}",
        "{sigma_def({n},{1},{k},{frac({1},{(3*n-1)*(3*n+2)*(3*n+5)})})}",
        "{sigma_def({n},{1},{k},{n*factorial({n})})}",
        "{sigma_def({k},{1},{n},{frac({k},{factorial({k+1})})})}",
        "{sigma_def({k},{1},{n},{frac({-k^2-k+1},{k*(k+1)})})}",
        "{sigma_def({n},{1},{k},{frac({2*n+1},{n^2*(n+1)^2})})}",
        "{sigma_def({n},{1},{m},{2*(n+3^(n-1))-3})}",
        "{sigma_def({n},{1},{k},{15-4*n-frac({1},{5^n})})}",
        "{sigma_def({k},{1},{n},{frac({5*(10^k-1)},{9})})}",
    ] {
        let sol = solve_verified(proto, None);
        assert!(matches!(sol.answer, Answer::Expr(_)));
    }
}

#[test]
fn exponential_sequence_limits_at_infinity_solve_and_verify() {
    for proto in [
        "{lim({n},{inf},{4*(frac({6},{7}))^n-63})}",
        "{lim({n},{inf},{frac({1+2^(-n)},{1+3^(-n)})})}",
        "{lim({n},{inf},{frac({1+2^(-n)+3*5^(-n)},{7+3^(-n)+7^(-n)})})}",
        "{lim({n},{inf},{frac({2^n+3^n},{3^(n+1)})})}",
        "{lim({n},{inf},{frac({2^n+3^n+4^n},{4^(n+1)+3})})}",
    ] {
        let sol = solve_verified(proto, None);
        assert!(matches!(sol.answer, Answer::Expr(_)));
    }
}

#[test]
fn sequence_limits_of_closed_form_sums_solve_and_verify() {
    for (proto, expected) in [
        (
            r"{lim({n},{\infty},{sigma_def({k},{1},{n},{frac({1},{(2k-1)(2k+1)})})})}",
            r"{frac({1},{2})}",
        ),
        (
            r"{lim({n},{\infty},{frac({sigma_def({k},{1},{n},{3k-2})},{n^2})})}",
            r"{frac({3},{2})}",
        ),
        (
            r"{lim({n},{\infty},{frac({sigma_def({k},{1},{n},{k^2})},{(n+1)(n+2)})-frac({n},{3})})}",
            r"{-frac({1},{2})}",
        ),
        (
            r"{lim({n},{\infty},{frac({sigma_def({k},{0},{n-1},{2^k})},{2^(n+1)})})}",
            r"{frac({1},{2})}",
        ),
        (
            r"{lim({n},{\infty},{frac({sigma_def({k},{1},{n},{k*(k+1)})},{2n^3+1})})}",
            r"{frac({1},{6})}",
        ),
        (
            r"{lim({n},{\infty},{sigma_def({k},{0},{n-1},{frac({1},{2^k})})})}",
            r"{2}",
        ),
    ] {
        let sol = solve_verified(proto, None);
        assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
        let Answer::Expr(ans) = &sol.answer else {
            panic!("expected Expr answer for {proto}, got {:?}", sol.answer);
        };
        let exp = math_core::canon(&expr(expected)).expect("canon expected");
        assert_eq!(ans, &exp, "mismatch for {proto}");
    }
}

#[test]
fn squared_sqrt_equations_preserve_radicand_domain_guards() {
    for (proto, expected_count) in [
        (r"{x^2+(root2({x}))^2-2=0}", 1),
        (r"{x^2-3*(root2({x}))^2-4=0}", 1),
        (r"{x^2+(root2({x-2}))^2-5=0}", 1),
        (r"{x^2-(root2({x+3}))^2-8=0}", 2),
        (r"{x^2+root2({x^2})-2=0}", 2),
        (r"{x^2-3*root2({x^2})-4=0}", 2),
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
        let Answer::RootSet { roots, .. } = &sol.answer else {
            panic!("expected RootSet for {proto}, got {:?}", sol.answer);
        };
        assert_eq!(
            roots.len(),
            expected_count,
            "root count mismatch for {proto}: {roots:?}"
        );
    }
}

#[test]
fn derivative_eval_at_trig_and_nth_root_points_are_proved() {
    for (proto, expected) in [
        (
            r"{function({eval_at},{derivation_diff({x},{(sin({x^2}))^2})},{x},{0})}",
            r"{0}",
        ),
        (
            r"{function({eval_at},{derivation_diff({x},{frac({root2({x-1})+root({5},{x-1})},{root({3},{x-1})})})},{x},{2})}",
            r"{frac({1},{30})}",
        ),
        (
            r"{function({eval_at},{derivation_diff({x},{5*(x+1)^2*root({5},{x-1})})},{x},{2})}",
            r"{39}",
        ),
    ] {
        let sol = solve_verified(proto, None);
        assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
        let Answer::Expr(ans) = &sol.answer else {
            panic!("expected Expr answer for {proto}, got {:?}", sol.answer);
        };
        let exp = math_core::canon(&expr(expected)).expect("canon expected");
        assert_eq!(ans, &exp, "mismatch for {proto}");
    }
}

#[test]
fn generalized_harmonic_trig_equations_solve_and_verify() {
    for proto in [
        r"{sin({3x})+frac({root2({3})},{2})*sin({5x})+frac({1},{2})*cos({5x})=0}",
        r"{cos({4x})*cos({\pi+2x})-sin({2x})*cos({frac({\pi},{2})-4x})=frac({root2({2})},{2})*sin({4x})}",
        r"{(sin({2x})+root2({3})*cos({2x}))^2=2-2*cos({frac({2\pi},{3})-x})}",
        r"{sin({2x})+sin({\pi-8x})=root2({2})*cos({3x})}",
        r"{sin({frac({\pi},{2})+3x})-sin({\pi-5x})=root2({3})*(cos({5x})-sin({3x}))}",
        r"{sin({deg({15})+x})+sin({deg({45})-x})=1}",
        r"{sin({deg({15})+x})+cos({deg({45})+x})+0.5=0}",
        r"{sin({6x})+sin({2x})=0.5*tan({2x})}",
        r"{sin({frac({x},{2})})*cos({frac({3x},{2})})-frac({1},{root2({3})})*sin({2x})=sin({frac({3x},{2})})*cos({frac({x},{2})})}",
    ] {
        let sol = solve_verified(proto, Some("x"));
        assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
        assert!(
            matches!(sol.answer, Answer::PeriodicSet { .. }),
            "expected PeriodicSet for {proto}, got {:?}",
            sol.answer
        );
    }
}

#[test]
fn generalized_homogeneous_and_rational_tangent_trig_equations_solve_and_verify() {
    for (proto, var) in [
        (r"{1-cos({\pi+x})-sin({frac({3\pi+x},{2})})=0}", "x"),
        (r"{2*(tan({frac({t},{2})})-1)=cos({t})}", "t"),
        (r"{2*(tan({x}))^3-2*(tan({x}))^2+3*tan({x})-3=0}", "x"),
        (r"{2*(tan({3x}))^4-3*(tan({3x}))^2+1=0}", "x"),
        (r"{3*(cos({x}))^2=(sin({x}))^2+sin({2x})}", "x"),
        (
            r"{4*sin({x})*cos({frac({\pi},{2})-x})+4*sin({\pi+x})*cos({x})+2*sin({frac({3\pi},{2})-x})*cos({\pi+x})=1}",
            "x",
        ),
        (
            r"{2*sin({x})*cos({frac({3\pi},{2})+x})-3*sin({\pi-x})*cos({x})+sin({frac({\pi},{2})+x})*cos({x})=0}",
            "x",
        ),
        (r"{frac({1},{cos({3t})})-6*cos({3t})=4*sin({3t})}", "t"),
        (
            r"{frac({tan({x})+cot({x})},{cot({x})-tan({x})})=6*cos({2x})+4*sin({2x})}",
            "x",
        ),
        (r"{frac({1},{(sin({2x}))^2})+tan({x})-cot({x})-4=0}", "x"),
    ] {
        let sol = solve_verified(proto, Some(var));
        assert_eq!(sol.confidence, Confidence::Proved, "{proto}");
        assert!(
            matches!(sol.answer, Answer::PeriodicSet { .. }),
            "expected PeriodicSet for {proto}, got {:?}",
            sol.answer
        );
    }
}
