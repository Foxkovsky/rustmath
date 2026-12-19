//! Integration and TCB-soundness tests for all 5 Epic 3 symbolic integration classes:
//! 3.1 Parametric & log-trig cyclic IBP
//! 3.2 Fractional-power, n-th root, and rationalizing-root integrands
//! 3.3 Hyperbolic powers & nested inverse-trig substitutions
//! 3.4 Parametric quadratic radicals
//! 3.5 Embedded definite integrals inside arithmetic expressions

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Domain, Expr, Obligation, Opts, RuleId, Step, StepDetail,
};
use math_core::verify::{VerificationContext, verify, verify_step};
use math_core::{parse_protocol, solve, to_expr_for_solve};

fn parse_expr(input: &str) -> Expr {
    let node = parse_protocol(input).unwrap_or_else(|e| panic!("parse failed for {input}: {e}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr failed for {input}: {e:?}"))
}

fn solve_verified(input: &str, min_steps: usize) -> math_core::ast::Solution {
    let expr = parse_expr(input);
    let sol =
        solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve failed for {input}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verify failed for {input}: {report:?}");
    assert!(
        sol.steps.len() >= min_steps,
        "expected >= {min_steps} steps for {input}, got {}",
        sol.steps.len()
    );
    sol
}

#[test]
fn epic_3_1_parametric_and_log_trig_cyclic_ibp() {
    for input in [
        "{integral({\\e^(a*x)*cos({b*x})},{x})}",
        "{integral({\\e^(a*x)*sin({b*x})},{x})}",
        "{integral({cos({ln({x})})},{x})}",
        "{integral({sin({ln({x})})},{x})}",
    ] {
        let sol = solve_verified(input, 2);
        assert!(matches!(sol.answer, Answer::Antiderivative { .. }));
    }
}

#[test]
fn epic_3_2_fractional_power_and_rationalizing_root_integrands() {
    for (input, min_steps) in [
        ("{integral({root({3},{x^2})},{x})}", 2),
        ("{integral({root({4},{x^3})},{x})}", 2),
        ("{integral({root({4},{x^(-1)})},{x})}", 2),
        ("{integral({frac({1},{root({n},{x})})},{x})}", 2),
        ("{integral({\\e^(root({3},{x}))},{x})}", 3),
        ("{integral({frac({x},{root({3},{x+1})})},{x})}", 3),
    ] {
        let sol = solve_verified(input, min_steps);
        assert!(matches!(sol.answer, Answer::Antiderivative { .. }));
    }

    let def = solve_verified(
        "{integral_def({0},{1},{root2({x})+root({3},{x^2})},{x})}",
        2,
    );
    assert_eq!(def.answer, Answer::Expr(Expr::rat(19, 15)));
}

#[test]
fn epic_3_3_hyperbolic_powers_and_nested_inverse_trig() {
    for (input, min_steps) in [
        ("{integral({(sinh({x}))^3},{x})}", 2),
        ("{integral({(cosh({x}))^3},{x})}", 2),
        ("{integral({(sinh({x}))^2*(cosh({x}))^2},{x})}", 2),
        ("{integral({(tanh({x}))^3},{x})}", 2),
        (
            "{integral({frac({asin({root2({x})})},{root2({1-x})})},{x})}",
            3,
        ),
    ] {
        let sol = solve_verified(input, min_steps);
        assert!(matches!(sol.answer, Answer::Antiderivative { .. }));
    }
}

#[test]
fn epic_3_4_parametric_quadratic_radicals() {
    for input in [
        "{integral({root2({x^2+a})},{x})}",
        "{integral({frac({1},{root2({x^2+a})})},{x})}",
        "{integral({frac({x^2},{root2({a^2-x^2})})},{x})}",
    ] {
        let sol = solve_verified(input, 2);
        assert!(matches!(sol.answer, Answer::Antiderivative { .. }));
    }
}

#[test]
fn epic_3_5_embedded_definite_integrals_and_tcb_soundness() {
    let mut scaled = solve_verified(r"{2\pi integral_def({1},{2},{x*frac({1},{x^2})},{x})}", 1);
    assert_eq!(scaled.steps.len(), 1);
    assert!(matches!(
        scaled.steps[0].detail,
        Some(StepDetail::SubProof(_))
    ));
    scaled.answer = Answer::Expr(Expr::int(0));
    assert!(!verify(&scaled).passed());

    for (input, expected) in [
        (
            "{frac({1},{2})*integral_def({0},{2},{x^2},{x})}",
            Expr::rat(4, 3),
        ),
        (
            "{frac({1},{3-1})*integral_def({1},{3},{x^2},{x})}",
            Expr::rat(13, 3),
        ),
        (
            "{2*integral_def({0},{1},{x},{x})+3*integral_def({0},{2},{x^2},{x})}",
            Expr::int(9),
        ),
        (
            "{integral_def({0},{\\pi},{sin({x})},{x})-integral_def({0},{frac({\\pi},{2})},{cos({x})},{x})}",
            Expr::int(1),
        ),
    ] {
        let sol = solve_verified(input, 2);
        assert_eq!(sol.answer, Answer::Expr(expected));
    }

    // Negative TCB check: forged embedded definite-integral value must be rejected.
    let problem = parse_expr("{frac({1},{2})*integral_def({0},{2},{x^2},{x})}");
    let real_sol = solve_verified("{frac({1},{2})*integral_def({0},{2},{x^2},{x})}", 2);
    let Some(StepDetail::SubProof(mut forged_sub)) = real_sol.steps[0].detail.clone() else {
        panic!("expected SubProof on embedded definite integral step");
    };
    forged_sub.answer = Answer::Expr(Expr::int(999));
    let forged_step = Step::transform(
        RuleId::new("integrate_definite"),
        problem.clone(),
        parse_expr("{frac({1},{2})*999}"),
        Obligation::IntegralStep { subst: None },
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(forged_sub));
    let real = Domain::real();
    let ctx = VerificationContext::new(&problem, None, &[], &real, None);
    let report = verify_step(&ctx, &forged_step, 0);
    assert!(
        !report.passed(),
        "forged embedded SubProof must fail verification"
    );

    // Parametric embedded definite integral `a + ∫_0^1 x dx` must solve cleanly (no NoOpTransform).
    let param_sol = solve_verified("{a+integral_def({0},{1},{x},{x})}", 2);
    assert!(matches!(param_sol.answer, Answer::Expr(_)));
}

#[test]
fn epic_3_negative_tcb_domain_escalation_rejected() {
    use math_core::ast::{BaseSet, Constraint};

    let problem = parse_expr("{a+integral_def({0},{1},{x},{x})}");
    let real_sol = solve_verified("{a+integral_def({0},{1},{x},{x})}", 2);
    let Some(StepDetail::SubProof(mut esc_sub)) = real_sol.steps[0].detail.clone() else {
        panic!("expected SubProof");
    };
    esc_sub
        .domain
        .insert(Constraint::positive(parse_expr("{a}")));
    let esc_step = Step::transform(
        RuleId::new("integrate_definite"),
        problem.clone(),
        parse_expr("{a+frac({1},{2})}"),
        Obligation::IntegralStep { subst: None },
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(esc_sub));
    let real = Domain::real();
    let ctx = VerificationContext::new(&problem, None, &[], &real, None);
    assert!(!verify_step(&ctx, &esc_step, 0).passed());

    let Some(StepDetail::SubProof(mut c_sub)) = real_sol.steps[0].detail.clone() else {
        panic!("expected SubProof");
    };
    c_sub.domain.base_set = BaseSet::Complex;
    let c_step = Step::transform(
        RuleId::new("integrate_definite"),
        problem.clone(),
        parse_expr("{a+frac({1},{2})}"),
        Obligation::IntegralStep { subst: None },
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(c_sub));
    assert!(!verify_step(&ctx, &c_step, 0).passed());
}

#[test]
fn epic_3_negative_tcb_outer_pole_zero_denom_and_even_root() {
    let real = Domain::real();
    let real_sol = solve_verified("{a+integral_def({0},{1},{x},{x})}", 2);
    let pole_prob = parse_expr("{0*frac({1},{a})+integral_def({0},{1},{x},{x})}");
    let pole_step = Step::transform(
        RuleId::new("integrate_definite"),
        pole_prob.clone(),
        parse_expr("{frac({1},{2})}"),
        Obligation::IntegralStep { subst: None },
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(real_sol.steps[0].detail.clone().unwrap());
    let pole_ctx = VerificationContext::new(&pole_prob, None, &[], &real, None);
    assert!(!verify_step(&pole_ctx, &pole_step, 0).passed());

    // `sqrt_pull_sq_denom` must NOT erase `c = 0` pole `(1 + 0^(-2))^(-1/2) == 0`.
    let bad_zero = parse_expr("{(1+0^(-2))^(-frac({1},{2}))}");
    let z_ans = Answer::Expr(Expr::int(0));
    let z_ctx = VerificationContext::new(&bad_zero, None, &[], &real, Some(&z_ans));
    let z_step = Step::conclusion(
        RuleId::new("expr_simplify"),
        bad_zero.clone(),
        Expr::int(0),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    );
    assert!(!verify_step(&z_ctx, &z_step, 0).passed());

    // Even root of even power `root(4, x^2)` must NOT drop `|x|`.
    let even_rad = parse_expr("{integral({root({4},{x^2})},{x})}");
    if let Ok(sol) = solve(&even_rad, &Opts::new()) {
        assert!(verify(&sol).passed());
    }

    // Embedded definite integral yielding `0^0` must fail closed without `NonZero(0)` guard.
    let zero_sol = solve_verified("{1+integral_def({-1},{1},{x},{x})}", 2);
    let Some(StepDetail::SubProof(zero_sub)) = zero_sol.steps[0].detail.clone() else {
        panic!("expected SubProof on embedded definite integral step");
    };
    let pow0_prob = parse_expr("{(integral_def({-1},{1},{x},{x}))^0}");
    let pow0_step = Step::transform(
        RuleId::new("integrate_definite"),
        pow0_prob.clone(),
        Expr::int(1),
        Obligation::IntegralStep { subst: None },
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::SubProof(zero_sub));
    let pow0_ctx = VerificationContext::new(&pow0_prob, None, &[], &real, None);
    assert!(!verify_step(&pow0_ctx, &pow0_step, 0).passed());
}
