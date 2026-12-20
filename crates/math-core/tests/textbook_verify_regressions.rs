//! Regression tests for high-impact verification and black-box failures across textbook suites.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    AnalysisMode, Answer, MethodId, Opts, StepDetail, SymbolId, parse_protocol, solve, to_expr,
    verify,
};

fn solve_verified(proto: &str, target: Option<&str>) -> math_core::Solution {
    let ast = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    let expr = to_expr(&ast).unwrap_or_else(|e| panic!("to_expr failed for {proto}: {e:?}"));
    let mut opts = Opts::new();
    if let Some(v) = target {
        opts = opts.with_target_var(SymbolId::new(v));
    }
    let sol = solve(&expr, &opts).unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let report = verify::verify(&sol);
    assert!(
        report.passed(),
        "verification failed for {proto}: {report:?}"
    );
    sol
}

#[test]
fn powers_logs_symbolic_square_root_starts_from_problem() {
    let sol = solve_verified("{root2({4*a^2})}", None);
    assert!(matches!(
        sol.method,
        MethodId::ArithmeticStandard | MethodId::PowersLogsStandard
    ));
    assert!(sol.steps.len() >= 2);
}

#[test]
fn trig_special_angle_nonzero_denominator_verified() {
    let sol = solve_verified(
        "{frac({6*sin({deg({30})})*cos({deg({30})})},{(cos({deg({30})}))^2-(sin({deg({30})}))^2})}",
        None,
    );
    assert_eq!(sol.method, MethodId::TrigStandard);
    assert!(sol.steps.len() >= 2);
}

#[test]
fn parametric_linear_inequality_reduces_constant_on_zero_branch() {
    let sol = solve_verified("{>({5*x-a},{a*x-3})}", Some("x"));
    assert_eq!(sol.method, MethodId::InequalityParametric);
    let Answer::Conditional { branches } = &sol.answer else {
        panic!("expected conditional answer, got {:?}", sol.answer);
    };
    assert_eq!(branches.len(), 3);
}

#[test]
fn parametric_quadratic_perfect_square_leading_and_discriminant() {
    let sol1 = solve_verified("{=({a^2*x^2-4},{0})}", Some("x"));
    assert_eq!(sol1.method, MethodId::ParametricStandard);
    let Answer::Conditional { branches } = &sol1.answer else {
        panic!("expected conditional answer, got {:?}", sol1.answer);
    };
    assert_eq!(branches.len(), 2);

    let sol2 = solve_verified("{=({x^2+5*a*x+4*a^2},{0})}", Some("x"));
    assert_eq!(sol2.method, MethodId::ParametricStandard);
    let Answer::Conditional { branches } = &sol2.answer else {
        panic!("expected conditional answer, got {:?}", sol2.answer);
    };
    assert_eq!(branches.len(), 2);
}

#[test]
fn nonlinear_rational_system_strips_spurious_pole_roots() {
    let sol = solve_verified(
        "{system({=({frac({6},{x+y})+frac({5},{x-y})},{7})},{=({frac({3},{x+y})-frac({2},{x-y})},{-1})})}",
        None,
    );
    assert_eq!(sol.method, MethodId::SystemNonlinear);
    let Answer::SolutionTuples { tuples, .. } = &sol.answer else {
        panic!("expected tuple answer, got {:?}", sol.answer);
    };
    assert_eq!(tuples.len(), 1);
}

#[test]
fn inequality_system_with_logarithm_verified() {
    let sol = solve_verified(
        "{system({>({frac({x+8},{x+2})},{2})},{<({log({x-1},{10})},{1})})}",
        None,
    );
    assert_eq!(sol.method, MethodId::InequalitySystem);
    let Answer::IntervalSet { intervals, .. } = &sol.answer else {
        panic!("expected interval set, got {:?}", sol.answer);
    };
    assert_eq!(intervals.len(), 1);
}

#[test]
fn leibniz_integral_derivative_with_sqrt_and_reciprocal_bounds() {
    let sol = solve_verified(
        "{derivation_diff({x},{integral_def({frac({1},{x})},{root2({x})},{sin({t^2})},{t})})}",
        None,
    );
    assert_eq!(sol.method, MethodId::DerivStandard);
    assert!(sol.steps.len() >= 2);
}

#[test]
fn taylor_expansion_preserves_original_problem_ast_for_certificate() {
    for proto in [
        "{taylor({frac({3},{1+z-2*z^2})},{z},{0},{5})}",
        "{taylor({ln({1+z-2*z^2})},{z},{0},{5})}",
    ] {
        let sol = solve_verified(proto, None);
        assert_eq!(sol.method, MethodId::TaylorExpand);
    }
}

#[test]
fn high_degree_polynomial_power_expands_in_multiple_verified_steps() {
    let sol = solve_verified("{(x^3-x^2+2)^7}", None);
    assert_eq!(sol.method, MethodId::PolyStandard);
    assert!(
        sol.steps.len() >= 2,
        "high-degree power should expand in >= 2 steps, got {}",
        sol.steps.len()
    );
    assert!(sol.steps.iter().any(|s| s.detail.is_some()));
}

#[test]
fn parametric_linear_square_leading_coeff_reduces_zero_branch() {
    let sol = solve_verified("{=({m*x^2-3},{4*x+1})}", Some("m"));
    assert_eq!(sol.method, MethodId::ParametricStandard);
    let Answer::Conditional { branches } = &sol.answer else {
        panic!("expected conditional answer, got {:?}", sol.answer);
    };
    assert_eq!(branches.len(), 2);
}

#[test]
fn fractional_power_constant_denominator_interval_verified() {
    let sol = solve_verified(
        "{frac({5^(-frac({1},{3}))-6^(-frac({1},{3}))},{1-0.7^(-frac({2},{7}))})}",
        None,
    );
    assert!(matches!(
        sol.method,
        MethodId::ArithmeticStandard | MethodId::PowersLogsStandard
    ));
}

#[test]
fn parametric_linear_no_solution_substitutes_zero_constraint() {
    for (proto, var) in [
        ("{=({x^2-(2*a-1)*x+1-a},{0})}", "a"),
        ("{=({x^2+2*(k-1)*x+3*k+1},{0})}", "k"),
    ] {
        let sol = solve_verified(proto, Some(var));
        assert_eq!(sol.method, MethodId::ParametricStandard);
    }
}

#[test]
fn parametric_quadratic_discriminant_proportional_to_lead_uses_ternary_split() {
    let sol = solve_verified("{=({a*(x^2-6*x+9)+4},{0})}", Some("x"));
    assert_eq!(sol.method, MethodId::ParametricStandard);
    let Answer::Conditional { branches } = &sol.answer else {
        panic!("expected conditional answer, got {:?}", sol.answer);
    };
    assert_eq!(branches.len(), 3);
}

#[test]
fn radical_inequality_le_zero_verifies_point_solution() {
    let sol = solve_verified("{<=({root2({x-2})},{0})}", Some("x"));
    assert_eq!(sol.method, MethodId::InequalityTranscendental);
    let Answer::IntervalSet { intervals, .. } = &sol.answer else {
        panic!("expected interval set, got {:?}", sol.answer);
    };
    assert_eq!(intervals.len(), 1);
}

#[test]
fn function_analysis_skips_removable_pole_in_sum_and_accepts_split_hyperbola() {
    for proto in ["{x^2-frac({abs({x})},{x})}", "{=({y},{frac({3},{x})-1})}"] {
        let ast = parse_protocol(proto).unwrap();
        let expr = to_expr(&ast).unwrap();
        let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
        let sol =
            solve(&expr, &opts).unwrap_or_else(|e| panic!("analyze failed for {proto}: {e:?}"));
        assert!(verify::verify(&sol).passed(), "verify failed for {proto}");
    }
}

#[test]
fn trig_of_inverse_trig_and_rational_log_power_identities_verified() {
    let sol1 = solve_verified("{tan({asec({frac({13},{5})})})}", None);
    assert_eq!(sol1.method, MethodId::TrigStandard);

    let sol2 = solve_verified(
        "{(81^(frac({1},{4})-frac({1},{2})*log({4},{9}))+25^(log({8},{125})))*49^(log({2},{7}))}",
        None,
    );
    assert_eq!(sol2.method, MethodId::PowersLogsStandard);
}

#[test]
fn constant_trig_fallback_attaches_explicit_calculation_line() {
    let sol = solve_verified(
        "{tan({frac({7*\\pi},{8})})+cot({frac({7*\\pi},{8})})}",
        None,
    );
    assert_eq!(sol.method, MethodId::TrigStandard);
    assert!(matches!(
        sol.steps.last().and_then(|s| s.detail.as_ref()),
        Some(StepDetail::Calculations(lines)) if !lines.is_empty() && lines[0].lhs.is_some()
    ));
}

#[test]
fn inequality_systems_with_abs_biquadratic_and_same_base_exp_verify() {
    for proto in [
        "{system({<({-1},{abs({2*x-3})})},{<({abs({2*x-3})},{7})})}",
        "{system({>({3*(1-frac({x},{2}))},{2*x-1})},{<({abs({x-1})+abs({x-2})},{3-x})})}",
        "{system({>({x^4-10*x^2},{-9})},{<({x^4-10*x^2},{56})})}",
        "{system({>=({(frac({3},{5}))^(x^4+36)},{(frac({3},{5}))^(13*x^2)})},{<({(frac({3},{5}))^(x^4+36)},{(frac({3},{5}))^(12*x^2)})})}",
        "{>({log({729},{x^2-3})},{3})}",
    ] {
        let _ = solve_verified(proto, Some("x"));
    }
}

#[test]
fn nested_product_square_roots_verify() {
    let _ = solve_verified("{root2({2*b*3*a*8*a*12*b})}", None);
    let _ = solve_verified("{root2({30*a^7*45*b^3*75*b^5*98*a^3})}", None);
}

#[test]
fn function_analysis_with_perfect_square_radicals_verifies() {
    for proto in [
        "{=({y},{root2({x^2-4*x+4})+root2({x^2-8*x+16})+root2({x^2-12*x+36})})}",
        "{2*x+x*root2({x^2})}",
        "{x^2-3*x-root2({(3*x-9)^2})}",
        "{x*root2({(x-3)^2})-3*x+8}",
        "{x*(abs({x})-4)}",
    ] {
        let ast = parse_protocol(proto).unwrap();
        let expr = to_expr(&ast).unwrap();
        let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
        let sol =
            solve(&expr, &opts).unwrap_or_else(|e| panic!("analyze failed for {proto}: {e:?}"));
        assert!(verify::verify(&sol).passed(), "verify failed for {proto}");
    }
}

#[test]
fn trig_quadrant_shifts_inverse_combinations_and_affine_multiples_verify() {
    for (proto, target) in [
        (
            "{frac({(1+(tan({a-deg({90})}))^2)*((sin({a-deg({270})}))^(-2)-1)},{(1+(cot({a+deg({270})}))^2)*(cos({a+deg({90})}))^(-2)})}",
            None,
        ),
        (
            "{(sin({atan({frac({1},{2})})-atan({-frac({1},{3})})}))^2}",
            None,
        ),
        (
            "{tan({2*acos({frac({5},{root2({26})})})-asin({frac({12},{13})})})}",
            None,
        ),
        (
            "{(sin({frac({1},{2})*asin({frac({4},{5})})-2*atan({-2})}))^2}",
            None,
        ),
        (
            "{cot({frac({1},{2})*acos({frac({3},{5})})-2*acot({-frac({1},{2})})})}",
            None,
        ),
        (
            "{tan({frac({1},{2})*acos({frac({3},{5})})-3*acot({-2})})}",
            None,
        ),
        (
            "{cos({frac({1},{2})*acos({frac({3},{5})})-2*atan({-2})})}",
            None,
        ),
        (
            "{tan({frac({1},{2})*acos({frac({3},{5})})-2*atan({-2})})}",
            None,
        ),
        (
            "{tan({frac({3*\\pi},{4})-frac({1},{4})*asin({-frac({4},{5})})})}",
            None,
        ),
        (
            "{cot({frac({5*\\pi},{4})+frac({1},{4})*acos({-frac({4},{5})})})}",
            None,
        ),
        ("{=({cos({4*x+2})+3*sin({2*x+1})},{2})}", Some("x")),
    ] {
        let _ = solve_verified(proto, target);
    }
}
