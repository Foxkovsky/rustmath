//! Negative TCB soundness regression tests covering improper/split FTC primitive
//! discontinuities, reversed improper bounds, hidden odd-root zero divisors,
//! one-sided cusp domain checks, endpoint continuity/direction guards, zero
//! De Moivre root multiplicity, and infinity inside complex trig atoms.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Confidence, DivergenceKind, Domain, Expr, ExtremumKind, FuncKind, MathConst,
    MatrixCheckKind, Obligation, Parity, RuleId, Step, SymbolId,
};
use math_core::verify::fixtures::{extremum, function_analysis_answer, root, root_set};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{parse_protocol, to_expr_for_solve};

fn parse_expr(input: &str) -> Expr {
    let node = parse_protocol(input).unwrap_or_else(|e| panic!("parse failed for {input}: {e}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr failed for {input}: {e:?}"))
}

#[test]
fn rejects_improper_and_split_ftc_with_interior_primitive_jump() {
    let real = Domain::real();

    // Counterexample 1a: ∫_0^2 (1/sqrt(x) + 1/(1+(x-1)^2)) dx with discontinuous primitive
    // F(x) = 2*sqrt(x) - atan(1/(x-1)) (jump of pi at x = 1) claiming F(2) - F(0+) = 2*sqrt(2) - pi/2.
    let prob =
        parse_expr("{integral_def({0},{2},{frac({1},{root2({x})})+frac({1},{1+(x-1)^2})},{x})}");
    let jump_prim = parse_expr("{2*root2({x})-atan({frac({1},{x-1})})}");
    let bogus_val = parse_expr("{2*root2({2})-frac({\\pi},{2})}");
    let ans = Answer::Expr(bogus_val.clone());
    let ctx = VerificationContext::new(&prob, None, &[], &real, Some(&ans));
    let step = Step::conclusion(
        RuleId::new("integrate_improper"),
        prob.clone(),
        bogus_val,
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![jump_prim],
    );
    assert!(
        verify_step(&ctx, &step, 0).failure.is_some(),
        "improper_integral must reject witness primitive with interior jump discontinuity"
    );

    // Counterexample 1b: ∫_{-1}^2 (x^(-1/3) + 1/(1+(x-1)^2)) dx split at c = 0 with
    // discontinuous primitive F(x) = (3/2)*x^(2/3) - atan(1/(x-1)) (jump at x = 1 in (0, 2)).
    let split_prob =
        parse_expr("{integral_def({-1},{2},{x^(frac({-1},{3}))+frac({1},{1+(x-1)^2})},{x})}");
    let split_prim = parse_expr("{frac({3},{2})*x^(frac({2},{3}))-atan({frac({1},{x-1})})}");
    let split_bogus = parse_expr("{frac({3},{2})*(2^(frac({2},{3}))-1)-frac({\\pi},{2})}");
    let split_ans = Answer::Expr(split_bogus.clone());
    let split_ctx = VerificationContext::new(&split_prob, None, &[], &real, Some(&split_ans));
    let split_step = Step::conclusion(
        RuleId::new("integrate_improper"),
        split_prob.clone(),
        split_bogus,
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![split_prim, Expr::int(0)],
    );
    assert!(
        verify_step(&split_ctx, &split_step, 0).failure.is_some(),
        "verify_interior_split must reject witness primitive with jump inside a sub-interval"
    );
}

#[test]
fn rejects_reversed_bounds_improper_divergence_with_inverted_sign() {
    let real = Domain::real();

    // Counterexample 2: ∫_1^0 (1/x^2) dx = -inf, NOT +inf.
    let prob = parse_expr("{integral_def({1},{0},{frac({1},{x^2})},{x})}");
    let prim = parse_expr("{frac({-1},{x})}");
    let bogus_div = Answer::Diverges {
        kind: DivergenceKind::PosInfinity,
    };
    let ctx = VerificationContext::new(&prob, None, &[], &real, Some(&bogus_div));
    let step = Step::conclusion(
        RuleId::new("integrate_improper"),
        prob.clone(),
        Expr::Const(MathConst::Infinity),
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![prim],
    );
    assert!(
        verify_step(&ctx, &step, 0).failure.is_some(),
        "reversed bounds ∫_1^0 1/x^2 dx must reject Diverges(PosInfinity)"
    );
}

#[test]
fn rejects_hidden_zero_divisor_collapse_in_odd_root_equivalence() {
    let real = Domain::real();

    // Counterexample 3: d/dx(x) claiming 2 + 2*cbrt((cbrt(x)^3 - x)^(-1))^3 - cbrt(2*(cbrt(x)^3 - x)^(-1))^3.
    let x = Expr::sym("x");
    let cbrt_x = Expr::func(FuncKind::Root, vec![Expr::int(3), x.clone()]);
    let zero_div = Expr::add(vec![
        Expr::pow(cbrt_x, Expr::int(3)),
        Expr::mul(vec![Expr::int(-1), x.clone()]),
    ]);
    let inv_zero_div = Expr::pow(zero_div, Expr::int(-1));
    let term1 = Expr::mul(vec![
        Expr::int(2),
        Expr::pow(
            Expr::func(FuncKind::Root, vec![Expr::int(3), inv_zero_div.clone()]),
            Expr::int(3),
        ),
    ]);
    let term2 = Expr::mul(vec![
        Expr::int(-1),
        Expr::pow(
            Expr::func(
                FuncKind::Root,
                vec![Expr::int(3), Expr::mul(vec![Expr::int(2), inv_zero_div])],
            ),
            Expr::int(3),
        ),
    ]);
    let bogus_deriv = Expr::add(vec![Expr::int(2), term1, term2]);
    let deriv_prob = Expr::deriv(x, Some(SymbolId::new("x")), 1);
    let ans = Answer::Expr(bogus_deriv.clone());
    let ctx = VerificationContext::new(&deriv_prob, None, &[], &real, Some(&ans));
    let step = Step::conclusion(
        RuleId::new("deriv_basic"),
        deriv_prob.clone(),
        bogus_deriv,
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    assert!(
        verify_step(&ctx, &step, 0).failure.is_some(),
        "reduce_odd_roots must reject hidden zero-divisor collapse"
    );
}

#[test]
fn rejects_one_sided_domain_bypass_on_cusp_extremum() {
    let x = SymbolId::new("x");
    let domain = Domain::real();

    // Counterexample 5: f(x) = 2x - |x| + (2/3)*(-x)^(3/2) is undefined for x > 0,
    // so x = 0 must NOT be certified as a critical point / local extremum.
    let prob = parse_expr("{2*x-abs({x})+frac({2},{3})*(-x)^(frac({3},{2}))}");
    let forged = function_analysis_answer(
        "x",
        domain.clone(),
        Vec::new(),
        Some(Expr::int(0)),
        Parity::Neither,
        Vec::new(),
        vec![Expr::int(0)],
        vec![extremum(ExtremumKind::LocalMin, Expr::int(0), Expr::int(0))],
        Vec::new(),
        Vec::new(),
    );
    let vars = vec![x.clone()];
    let ctx = VerificationContext::new(&prob, Some(&x), &vars, &domain, Some(&forged));
    let step = Step::conclusion(
        RuleId::new("func_analysis"),
        prob.clone(),
        prob.clone(),
        Obligation::FunctionAnalysisCheck,
        Confidence::Proved,
        Vec::new(),
    );
    assert!(
        verify_step(&ctx, &step, 0).failure.is_some(),
        "cusp verification must reject critical point where vanishing even root is undefined on approached side"
    );
}

#[test]
fn rejects_sym_endpoint_wrong_direction_and_sign_jump() {
    let real = Domain::real();

    // Counterexample 6a: ∫_{-1}^0 1/(2*sqrt(x)) dx with primitive sqrt(x) is undefined on (-1, 0).
    let bad_side_prob = parse_expr("{integral_def({-1},{0},{frac({1},{2*root2({x})})},{x})}");
    let sqrt_prim = parse_expr("{root2({x})}");
    let bad_val = Expr::int(0);
    let ans = Answer::Expr(bad_val.clone());
    let ctx = VerificationContext::new(&bad_side_prob, None, &[], &real, Some(&ans));
    let step = Step::conclusion(
        RuleId::new("integrate_improper"),
        bad_side_prob.clone(),
        bad_val,
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![sqrt_prim],
    );
    assert!(
        verify_step(&ctx, &step, 0).failure.is_some(),
        "sym_endpoint must reject sqrt(x) approached from LimitDir::Left at 0"
    );

    // Counterexample 6b: ∫_0^1 1/sqrt(x) dx = 2, NOT 3 via discontinuous primitive 2*sqrt(x) + sign(x)
    // (whose naive point substitution at x = 0 gives sign(0) = 0 while sign(1) = 1).
    let sign_prob = parse_expr("{integral_def({0},{1},{frac({1},{root2({x})})},{x})}");
    let sign_prim = Expr::add(vec![
        parse_expr("{2*root2({x})}"),
        Expr::func(FuncKind::Sign, vec![Expr::sym("x")]),
    ]);
    let bogus_three = Answer::Expr(Expr::int(3));
    let s_ctx = VerificationContext::new(&sign_prob, None, &[], &real, Some(&bogus_three));
    let s_step = Step::conclusion(
        RuleId::new("integrate_improper"),
        sign_prob.clone(),
        Expr::int(3),
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![sign_prim],
    );
    assert!(
        verify_step(&s_ctx, &s_step, 0).failure.is_some(),
        "sym_endpoint must reject discontinuous Sign(x) substitution at x = 0"
    );
}

#[test]
fn rejects_zero_demoivre_forged_multiplicity_and_complex_trig_infinity() {
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;

    // Counterexample 7: root(3, 0) with forged multiplicity = 99 must be rejected.
    let zero_root_prob = parse_expr("{root({3},{0})}");
    let forged_mult = root_set(vec![root(Expr::int(0), 99)]);
    let z_ctx =
        VerificationContext::new(&zero_root_prob, None, &[], &complex_dom, Some(&forged_mult));
    let z_step = Step::conclusion(
        RuleId::new("complex_arith_eval"),
        zero_root_prob.clone(),
        zero_root_prob.clone(),
        Obligation::ComplexIdentity { check_polar: false },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(
        verify_step(&z_ctx, &z_step, 0).failure.is_some(),
        "De Moivre z == 0 branch must verify root multiplicity"
    );

    // Counterexample 8: sin(inf) + i must NOT pass complex_poly_trig_zero (neither syntactically nor via determinant expansion).
    let sin_inf = Expr::func(FuncKind::Sin, vec![Expr::Const(MathConst::Infinity)]);
    let mat = Expr::det(Expr::matrix(vec![
        vec![
            Expr::add(vec![sin_inf.clone(), Expr::Const(MathConst::I)]),
            Expr::int(0),
        ],
        vec![Expr::int(0), Expr::int(1)],
    ]));
    let claimed = Expr::add(vec![Expr::Const(MathConst::I), sin_inf]);
    let c_ans = Answer::Expr(claimed.clone());
    let c_ctx = VerificationContext::new(&mat, None, &[], &complex_dom, Some(&c_ans));
    let c_step = Step::conclusion(
        RuleId::new("matrix_det_eval"),
        mat.clone(),
        claimed,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(
        verify_step(&c_ctx, &c_step, 0).failure.is_some(),
        "complex_poly_equiv must reject MathConst::Infinity inside sin/cos arguments"
    );
}
