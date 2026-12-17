//! Adversarial TCB soundness regression tests for improper integral discontinuity
//! scanning, dependent odd-root zero divisors, one-sided corner/cusp domains,
//! exact endpoint ordering, `Abs`/`Sign` side-sign guards, and complex trig atoms.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Confidence, CoreNode, CoreNodeType, DivergenceKind, Domain, Expr,
    ExtremumKind, FuncKind, MathConst, MatrixCheckKind, Obligation, Parity, RuleId, Step, SymbolId,
};
use math_core::verify::fixtures::{extremum, function_analysis_answer};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{parse_protocol, to_expr_for_solve};

fn parse_expr(input: &str) -> Expr {
    let node = parse_protocol(input).unwrap_or_else(|e| panic!("parse failed for {input}: {e}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr failed for {input}: {e:?}"))
}

fn def_int(lower: Expr, upper: Expr, body: Expr) -> Expr {
    Expr::integral(body, Some(SymbolId::new("x")), Some((lower, upper)))
}

fn assert_improper_rejected(prob: Expr, claimed: Expr, prim: Expr, msg: &str) {
    let real = Domain::real();
    let ans = Answer::Expr(claimed.clone());
    let ctx = VerificationContext::new(&prob, None, &[], &real, Some(&ans));
    let step = Step::conclusion(
        RuleId::new("integrate_improper"),
        prob.clone(),
        claimed,
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![prim],
    );
    assert!(verify_step(&ctx, &step, 0).failure.is_some(), "{msg}");
}

#[test]
fn rejects_reversed_inf_ray_pole_and_interior_sign_jump() {
    let x = Expr::sym("x");
    // Reversed infinite ray: ∫_0^{-inf} -1/(x+1)^2 dx has pole at x = -1 on (-inf, 0).
    let neg_inf = Expr::mul(vec![Expr::int(-1), Expr::Const(MathConst::Infinity)]);
    let rev_prob = def_int(
        Expr::int(0),
        neg_inf,
        Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(Expr::add(vec![x.clone(), Expr::int(1)]), Expr::int(-2)),
        ]),
    );
    let rev_prim = Expr::pow(Expr::add(vec![x.clone(), Expr::int(1)]), Expr::int(-1));
    assert_improper_rejected(
        rev_prob,
        Expr::int(-1),
        rev_prim,
        "must scan (-inf, 0) for reversed infinite bounds and catch pole at x = -1",
    );

    // Interior Sign jump: F = 2*sqrt(x) + sign(x - 1) on [0, 2] jumps by +2 at x = 1.
    let sign_prob = parse_expr("{integral_def({0},{2},{frac({1},{root2({x})})},{x})}");
    let sign_prim = Expr::add(vec![
        parse_expr("{2*root2({x})}"),
        Expr::func(FuncKind::Sign, vec![Expr::add(vec![x, Expr::int(-1)])]),
    ]);
    assert_improper_rejected(
        sign_prob,
        parse_expr("{2*root2({2})+2}"),
        sign_prim,
        "numeric_scan must catch interior Sign(x - 1) jump in witness primitive",
    );
}

#[test]
fn rejects_distant_unbounded_pole_and_nonlin_trig_pole() {
    let x = Expr::sym("x");
    // Distant pole beyond 1e9 on (0, +inf): x = 2_000_000_000.
    let big = Expr::int(2_000_000_000);
    let shifted = Expr::add(vec![x.clone(), Expr::mul(vec![Expr::int(-1), big])]);
    let dist_prob = def_int(
        Expr::int(0),
        Expr::Const(MathConst::Infinity),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(shifted.clone(), Expr::int(-2)),
        ]),
    );
    assert_improper_rejected(
        dist_prob,
        Expr::rat(1, 2_000_000_000),
        Expr::pow(shifted, Expr::int(-1)),
        "exact Cauchy bound must catch pole beyond 1e9 on (0, +inf)",
    );

    // Nonlinear trig pole: F = 2*sqrt(x) + atan(tan(x^2)) jumps by pi at sqrt(pi/2) in (0, 2).
    let trig_prob = parse_expr("{integral_def({0},{2},{frac({1},{root2({x})})+2*x},{x})}");
    let x_sq = Expr::pow(x, Expr::int(2));
    let trig_prim = Expr::add(vec![
        parse_expr("{2*root2({x})}"),
        Expr::func(FuncKind::Atan, vec![Expr::func(FuncKind::Tan, vec![x_sq])]),
    ]);
    let bogus_trig = Expr::add(vec![
        parse_expr("{2*root2({2})}"),
        Expr::func(
            FuncKind::Atan,
            vec![Expr::func(FuncKind::Tan, vec![Expr::int(4)])],
        ),
    ]);
    assert_improper_rejected(
        trig_prob,
        bogus_trig,
        trig_prim,
        "trig_guard must fail closed on degree > 1 tan(x^2) interior poles",
    );
}

#[test]
fn rejects_dependent_odd_root_zero_divisor_collapse() {
    let real = Domain::real();
    let r1 = Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::int(-8)]);
    let z = Expr::add(vec![r1.clone(), Expr::int(2)]);
    let q = Expr::add(vec![
        Expr::pow(r1.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-2), r1]),
        Expr::int(4),
    ]);
    let inv_z = Expr::pow(z, Expr::int(-1));
    let term1 = Expr::mul(vec![
        Expr::int(2),
        Expr::pow(
            Expr::func(FuncKind::Root, vec![Expr::int(3), inv_z.clone()]),
            Expr::int(3),
        ),
    ]);
    let term2 = Expr::mul(vec![
        Expr::int(-1),
        Expr::pow(
            Expr::func(
                FuncKind::Root,
                vec![Expr::int(3), Expr::mul(vec![Expr::int(2), inv_z])],
            ),
            Expr::int(3),
        ),
    ]);
    let forged = Expr::add(vec![Expr::int(1), q, term1, term2]);
    let prob = Expr::deriv(Expr::sym("x"), Some(SymbolId::new("x")), 1);
    let ans = Answer::Expr(forged.clone());
    let ctx = VerificationContext::new(&prob, None, &[], &real, Some(&ans));
    let step = Step::conclusion(
        RuleId::new("deriv_rule"),
        prob.clone(),
        forged,
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    assert!(
        verify_step(&ctx, &step, 0).failure.is_some(),
        "odd_root_poly_equiv must reject multi-term odd-root zero-divisor denominators"
    );
}

#[test]
fn rejects_abs_corner_and_zero_power_one_sided_domain_bypass() {
    let x = SymbolId::new("x");
    let vars = vec![x.clone()];
    let domain = Domain::real();
    for expr_src in [
        "{abs({x})+frac({2},{3})*(-x)^(frac({3},{2}))}",
        "{x^(frac({2},{3}))+(1+root2({-x}))^0}",
    ] {
        let prob = parse_expr(expr_src);
        let y0 = if expr_src.contains("abs") { 0 } else { 1 };
        let forged = function_analysis_answer(
            "x",
            domain.clone(),
            Vec::new(),
            Some(Expr::int(y0)),
            Parity::Neither,
            Vec::new(),
            vec![Expr::int(0)],
            vec![extremum(
                ExtremumKind::LocalMin,
                Expr::int(0),
                Expr::int(y0),
            )],
            Vec::new(),
            Vec::new(),
        );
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
            "must reject one-sided domain bypass for {expr_src}"
        );
    }
}

#[test]
fn rejects_side_sign_abs_flip() {
    let real = Domain::real();
    let x = Expr::sym("x");
    let u = Expr::add(vec![
        x.clone(),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Abs, vec![x.clone()]),
        ]),
    ]);
    let abs_prob = def_int(
        Expr::int(0),
        Expr::int(1),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-2), Expr::func(FuncKind::Sign, vec![x])]),
            ]),
            Expr::pow(u.clone(), Expr::int(-2)),
        ]),
    );
    let neg_div = Answer::Diverges {
        kind: DivergenceKind::NegInfinity,
    };
    let a_ctx = VerificationContext::new(&abs_prob, None, &[], &real, Some(&neg_div));
    let a_step = Step::conclusion(
        RuleId::new("integrate_improper"),
        abs_prob.clone(),
        abs_prob.clone(),
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![Expr::pow(u, Expr::int(-1))],
    );
    assert!(
        verify_step(&a_ctx, &a_step, 0).failure.is_some(),
        "side_sign must not fold diff(|x|) -> sign(0) = 0 to invert divergence sign"
    );
}

#[test]
fn rejects_float_cancel_bounds_and_add_pi_pole() {
    let real = Domain::real();
    let x = Expr::sym("x");
    let neg_div = Answer::Diverges {
        kind: DivergenceKind::NegInfinity,
    };
    // Float-cancellation upper bound b = 10^16 + 1 - 10^16 - 1/2 = +1/2 > 0.
    let ten16 = Expr::int(10_000_000_000_000_000);
    let b = Expr::add(vec![
        ten16.clone(),
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), ten16]),
        Expr::rat(-1, 2),
    ]);
    let cancel_prob = def_int(Expr::int(0), b, Expr::pow(x.clone(), Expr::int(-2)));
    let b_ctx = VerificationContext::new(&cancel_prob, None, &[], &real, Some(&neg_div));
    let b_step = Step::conclusion(
        RuleId::new("integrate_improper"),
        cancel_prob.clone(),
        cancel_prob.clone(),
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(x.clone(), Expr::int(-1)),
        ])],
    );
    assert!(
        verify_step(&b_ctx, &b_step, 0).failure.is_some(),
        "exact_bound_order must not invert 0 < 1/2 via f64 cancellation"
    );

    // Large shifted pi-sum pole: tan(x + 100000*pi + pi/2) has a pole at x = 0.
    let shift = Expr::add(vec![
        Expr::mul(vec![Expr::int(100_000), Expr::Const(MathConst::Pi)]),
        Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]),
    ]);
    let arg = Expr::add(vec![x, shift.clone()]);
    let sec_prob = def_int(
        Expr::int(0),
        Expr::int(1),
        Expr::pow(Expr::func(FuncKind::Sec, vec![arg.clone()]), Expr::int(2)),
    );
    let tan_prim = Expr::func(FuncKind::Tan, vec![arg]);
    let bogus_val = Expr::func(FuncKind::Tan, vec![Expr::add(vec![Expr::int(1), shift])]);
    assert_improper_rejected(
        sec_prob,
        bogus_val,
        tan_prim,
        "trig_const_avoids_pole must reject Add-form pi pole 100000*pi + pi/2",
    );
}

#[test]
fn rejects_complex_trig_pole_and_opaque_atoms() {
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;
    let bad_atoms = [
        Expr::func(
            FuncKind::Sin,
            vec![Expr::func(FuncKind::Cot, vec![Expr::int(0)])],
        ),
        Expr::func(
            FuncKind::Sin,
            vec![Expr::Opaque(CoreNode::leaf(
                CoreNodeType::Variable,
                "undef",
            ))],
        ),
    ];
    for atom in bad_atoms {
        let mat = Expr::det(Expr::matrix(vec![
            vec![
                Expr::add(vec![atom.clone(), Expr::Const(MathConst::I)]),
                Expr::int(0),
            ],
            vec![Expr::int(0), Expr::int(1)],
        ]));
        let claimed = Expr::add(vec![Expr::Const(MathConst::I), atom.clone()]);
        let ans = Answer::Expr(claimed.clone());
        let ctx = VerificationContext::new(&mat, None, &[], &complex_dom, Some(&ans));
        let step = Step::conclusion(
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
            verify_step(&ctx, &step, 0).failure.is_some(),
            "complex_poly_equiv must reject undefined trig argument {atom:?}"
        );
    }
}

#[test]
fn rejects_large_shift_trig_guard_precision_loss() {
    let x = Expr::sym("x");
    let big_shift = Expr::int(100_000_000_000_000_000);
    let arg = Expr::add(vec![x.clone(), big_shift.clone()]);
    let trig_prob = def_int(Expr::int(0), Expr::int(10), Expr::int(2));
    let trig_prim = Expr::add(vec![
        x,
        Expr::func(FuncKind::Atan, vec![Expr::func(FuncKind::Tan, vec![arg])]),
    ]);
    let bogus = Expr::add(vec![
        Expr::int(10),
        Expr::func(
            FuncKind::Atan,
            vec![Expr::func(
                FuncKind::Tan,
                vec![Expr::add(vec![Expr::int(10), big_shift.clone()])],
            )],
        ),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::func(
                FuncKind::Atan,
                vec![Expr::func(FuncKind::Tan, vec![big_shift])],
            ),
        ]),
    ]);
    assert_improper_rejected(
        trig_prob,
        bogus,
        trig_prim,
        "trig_guard must fail closed on huge-intercept f64/i64 precision loss",
    );
}

#[test]
fn rejects_complex_zero_pow_zero_and_neg_frac_zero_root() {
    let real = Domain::real();
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;
    let zero_pow_zero = Expr::pow(Expr::int(0), Expr::int(0));
    let mat = Expr::det(Expr::matrix(vec![
        vec![
            Expr::add(vec![zero_pow_zero, Expr::Const(MathConst::I)]),
            Expr::int(0),
        ],
        vec![Expr::int(0), Expr::int(1)],
    ]));
    let claimed = Expr::add(vec![Expr::int(1), Expr::Const(MathConst::I)]);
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
        "complex_poly_equiv::pow_frac must reject 0^0"
    );

    let z = Expr::add(vec![
        Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::int(-8)]),
        Expr::int(2),
    ]);
    let bogus_deriv = Expr::add(vec![
        Expr::int(1),
        Expr::pow(Expr::pow(z, Expr::rat(-1, 3)), Expr::int(-3)),
    ]);
    let d_prob = Expr::deriv(Expr::sym("x"), Some(SymbolId::new("x")), 1);
    let d_ans = Answer::Expr(bogus_deriv.clone());
    let d_ctx = VerificationContext::new(&d_prob, None, &[], &real, Some(&d_ans));
    let d_step = Step::conclusion(
        RuleId::new("deriv_rule"),
        d_prob.clone(),
        bogus_deriv,
        Obligation::DerivativeCheck,
        Confidence::Proved,
        Vec::new(),
    );
    assert!(
        verify_step(&d_ctx, &d_step, 0).failure.is_some(),
        "pow_odd_root_frac must guard negative fractional odd-root exponents"
    );
}
