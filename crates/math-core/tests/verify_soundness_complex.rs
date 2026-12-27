//! Complex-domain isolation, piecewise extrema, reciprocal trig, and TCB soundness regressions.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, BaseSet, Condition, ConditionalBranch, Confidence, Constraint, Domain,
    Expr, ExtremumKind, FuncKind, Guard, MathConst, Obligation, Opts, RelOp, SeriesCheckKind,
    SymbolId,
};
use math_core::verify::fixtures::{expression_answer, root, root_set, step};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[path = "verify_soundness_complex/poles.rs"]
mod poles;

fn parse_solve(proto: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(proto).unwrap()).unwrap()
}

#[test]
fn complex_base_set_isolates_real_only_reductions_and_complex_filter_works() {
    let x = SymbolId::new("x");
    let mut complex_domain = Domain::real();
    complex_domain.base_set = BaseSet::Complex;
    // Real-only identities must be rejected on BaseSet::Complex.
    let sqrt_x2 = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::pow(Expr::sym("x"), Expr::int(2))],
    );
    let abs_x = Expr::func(FuncKind::Abs, vec![Expr::sym("x")]);
    let ctx = VerificationContext::new(&sqrt_x2, Some(&x), &[], &complex_domain, None);
    let rep = verify_step(
        &ctx,
        &step(
            "forge_complex_sqrt",
            sqrt_x2.clone(),
            abs_x,
            Obligation::ExprIdentity,
        ),
        0,
    );
    assert!(rep.failure.is_some());

    // Forged NoSolution on `(|x|^2 - 1)/(x^2 - 1) = 0` over C must fail.
    let unit_circle = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(
                    Expr::func(FuncKind::Abs, vec![Expr::sym("x")]),
                    Expr::int(2),
                ),
                Expr::int(-1),
            ]),
            Expr::pow(
                Expr::add(vec![Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::int(-1)]),
                Expr::int(-1),
            ),
        ]),
        Expr::int(0),
    );
    let no_sol = Answer::NoSolution {
        base_set: BaseSet::Complex,
    };
    let ctx = VerificationContext::new(&unit_circle, Some(&x), &[], &complex_domain, Some(&no_sol));
    let rep = verify_step(
        &ctx,
        &step(
            "forge_complex_no_sol",
            unit_circle.clone(),
            Expr::int(0),
            Obligation::NoSolutionProof,
        ),
        0,
    );
    assert!(rep.failure.is_some());
}

#[test]
fn complex_opts_fail_closed_on_real_relations_and_filter_poles() {
    let x = SymbolId::new("x");
    // Real-domain equations/inequalities fail closed under --complex.
    let complex_opts = Opts::new().with_allow_complex(true);
    for input in [r"{\e^x=-1}", "{sin({x})=2}", "{x^2-1>0}"] {
        assert_eq!(
            solve(&parse_solve(input), &complex_opts).unwrap_err(),
            math_core::ast::Unsupported::OutOfScope("method_problem_mismatch"),
            "expected method_problem_mismatch for {input}"
        );
    }

    // Rational complex roots with excluded pole verify cleanly through DomainFilter.
    let filtered = solve(
        &parse_solve("{frac({(x^2+1)*(x-1)^2},{x-1})=0}"),
        &complex_opts,
    )
    .unwrap();
    assert!(verify(&filtered).passed());
    let Answer::RootSet { roots, .. } = &filtered.answer else {
        panic!("expected complex root set");
    };
    assert_eq!(roots.len(), 2);

    // Forged real-domain IdentityProof on unguarded `ln(x) - ln(x) = 0` must fail.
    let log_zero = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::ln(Expr::sym("x")),
            Expr::mul(vec![Expr::int(-1), Expr::ln(Expr::sym("x"))]),
        ]),
        Expr::int(0),
    );
    let real_domain = Domain::real();
    let id_ans = Answer::Identity(Domain::real());
    let ctx = VerificationContext::new(&log_zero, Some(&x), &[], &real_domain, Some(&id_ans));
    let rep = verify_step(
        &ctx,
        &step(
            "forge_log_id",
            Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(0)),
            Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(0)),
            Obligation::IdentityProof,
        ),
        0,
    );
    assert!(rep.failure.is_some());
}

#[test]
fn abs_piecewise_extrema_reciprocal_tan_cot_limits_and_literal_poles() {
    let x = SymbolId::new("x");
    // `|x| - 2x^2` finds exact LocalMin(0,0) and LocalMax(±1/4, 1/8).
    let abs_quad = solve(
        &parse_solve("{abs({x})-2*x^2}"),
        &Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties),
    )
    .unwrap();
    assert!(verify(&abs_quad).passed());
    let Answer::FunctionAnalysis(analysis) = &abs_quad.answer else {
        panic!("expected FunctionAnalysis");
    };
    assert_eq!(analysis.var, x);
    assert!(analysis.extrema.iter().any(|e| {
        e.kind == ExtremumKind::LocalMin && e.x == Expr::int(0) && e.y == Expr::int(0)
    }));
    assert_eq!(analysis.extrema.len(), 3);

    // `1/tan(x) = cot(3x)` drops the pole family `pi/2 + k*pi`.
    let tan_cot = solve(
        &parse_solve("{frac({1},{tan({x})})=cot({3*x})}"),
        &Opts::new(),
    )
    .unwrap();
    assert!(verify(&tan_cot).passed());
    assert!(matches!(tan_cot.answer, Answer::NoSolution { .. }));

    // Limit `sqrt(1/10000 - |x|)` at 0 succeeds; `x^(1/2)` at 0 (two-sided) is rejected.
    let small_rad = solve(
        &parse_solve("{lim({x},{0},{root2({frac({1},{10000})-abs({x})})})}"),
        &Opts::new(),
    )
    .unwrap();
    assert!(verify(&small_rad).passed());
    assert!(
        solve(
            &parse_solve("{lim({x},{0},{x^frac({1},{2})})}"),
            &Opts::new()
        )
        .is_err()
    );

    // Literal rational pole `(a*x)/(x-1) = a/(x-1)` splits to NoSolution on `a != 0`.
    let lit_pole = solve(
        &parse_solve("{frac({a*x},{x-1})=frac({a},{x-1})}"),
        &Opts::new().with_target_var(SymbolId::new("x")),
    )
    .unwrap();
    assert!(verify(&lit_pole).passed());
    let Answer::Conditional { branches } = &lit_pole.answer else {
        panic!("expected conditional answer for (a*x)/(x-1) = a/(x-1)");
    };
    assert!(
        branches
            .iter()
            .all(|b| !matches!(*b.answer, Answer::RootSet { .. }))
    );
}

#[test]
fn tcb_complex_root_sign_and_tautology_counterexamples_are_rejected() {
    let real = Domain::real();
    // 1. `|x|^2 - 1 = 0` under --complex must NOT solve as polynomial `x^2 - 1 = 0`.
    assert!(
        solve(
            &parse_solve("{abs({x})^2-1=0}"),
            &Opts::new().with_allow_complex(true)
        )
        .is_err()
    );
    // 2. Forged `root(2, -1)^2 = -1` and `|i^2| = i^2` over R must fail.
    let bad_root = Expr::pow(
        Expr::func(FuncKind::Root, vec![Expr::int(2), Expr::int(-1)]),
        Expr::int(2),
    );
    let ctx = VerificationContext::new(&bad_root, None, &[], &real, None);
    assert!(
        verify_step(
            &ctx,
            &step(
                "forge_root2_neg",
                bad_root.clone(),
                Expr::int(-1),
                Obligation::ExprIdentity
            ),
            0
        )
        .failure
        .is_some()
    );
    let abs_i2 = Expr::func(
        FuncKind::Abs,
        vec![Expr::pow(
            Expr::Const(math_core::ast::MathConst::I),
            Expr::int(2),
        )],
    );
    let i2 = Expr::pow(Expr::Const(math_core::ast::MathConst::I), Expr::int(2));
    let ctx2 = VerificationContext::new(&abs_i2, None, &[], &real, None);
    assert!(
        verify_step(
            &ctx2,
            &step("forge_abs_i2", abs_i2.clone(), i2, Obligation::ExprIdentity),
            0
        )
        .failure
        .is_some()
    );
    // 3. Forged NoSolution on tautology `x + 1/a = x + 1/a` with `NonZero(a)` must fail.
}

#[test]
fn tcb_tautology_and_limit_discontinuity_counterexamples_are_rejected() {
    let x = SymbolId::new("x");
    let real = Domain::real();
    let mut dom_a = Domain::real();
    dom_a.insert(Constraint::non_zero(Expr::sym("a")));
    let taut = parse_solve("{x+frac({1},{a})=x+frac({1},{a})}");
    let no_sol = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    let ctx3 = VerificationContext::new(&taut, Some(&x), &[], &dom_a, Some(&no_sol));
    assert!(
        verify_step(
            &ctx3,
            &step(
                "forge_taut",
                taut.clone(),
                Expr::int(0),
                Obligation::NoSolutionProof
            ),
            0
        )
        .failure
        .is_some()
    );
    // 4. Forged `lim_{x->0} sign(x) = 0` and `lim_{x->0-} sqrt(x) = 0` must fail.
    for bad_lim in [
        "{lim({x},{0},{sign({x})})}",
        "{lim_left({x},{0},{root2({x})})}",
    ] {
        let lim_expr = parse_solve(bad_lim);
        let ans = expression_answer(Expr::int(0));
        let lctx = VerificationContext::new(&lim_expr, Some(&x), &[], &real, Some(&ans));
        assert!(
            verify_step(
                &lctx,
                &step(
                    "forge_lim",
                    lim_expr.clone(),
                    Expr::int(0),
                    Obligation::LimitCheck
                ),
                0
            )
            .failure
            .is_some(),
            "{bad_lim}"
        );
    }
}

#[test]
fn telescoping_series_rejects_canceled_pole_and_accepts_shifted_safe_range() {
    let real = Domain::real();
    let k = SymbolId::new("k");
    let ks = Expr::sym("k");
    let safe_body = Expr::pow(
        Expr::mul(vec![
            Expr::add(vec![ks.clone(), Expr::int(3)]),
            Expr::add(vec![ks.clone(), Expr::int(4)]),
        ]),
        Expr::int(-1),
    );
    let safe_sum = Expr::sum(safe_body, k.clone(), Expr::int(1), Expr::int(23));
    let solved = solve(&safe_sum, &Opts::default()).expect("safe shifted telescoping sum");
    assert!(matches!(solved.answer, Answer::Expr(_)));
    let k_minus_5 = Expr::add(vec![ks.clone(), Expr::int(-5)]);
    let bad_body = Expr::mul(vec![
        k_minus_5.clone(),
        Expr::pow(
            Expr::mul(vec![
                k_minus_5,
                ks.clone(),
                Expr::add(vec![ks, Expr::int(1)]),
            ]),
            Expr::int(-1),
        ),
    ]);
    let bad_sum = Expr::sum(bad_body, k.clone(), Expr::int(1), Expr::int(10));
    let forged = Expr::rat(10, 11);
    let ans = expression_answer(forged.clone());
    let ctx = VerificationContext::new(&bad_sum, Some(&k), &[], &real, Some(&ans));
    assert!(
        verify_step(
            &ctx,
            &step(
                "forge_tele",
                bad_sum.clone(),
                forged,
                Obligation::SeriesCheck {
                    kind: SeriesCheckKind::Telescoping,
                }
            ),
            0
        )
        .failure
        .is_some()
    );
}

#[test]
fn geometric_ratio_one_rejects_wrong_sum() {
    let real = Domain::real();
    let k = SymbolId::new("k");
    let ones_sum = Expr::sum(Expr::int(1), k.clone(), Expr::int(0), Expr::int(4));
    let wrong_ones = expression_answer(Expr::int(99));
    let octx = VerificationContext::new(&ones_sum, Some(&k), &[], &real, Some(&wrong_ones));
    assert!(
        verify_step(
            &octx,
            &step(
                "forge_geo_one",
                ones_sum.clone(),
                Expr::int(99),
                Obligation::SeriesCheck {
                    kind: SeriesCheckKind::GeometricSum,
                }
            ),
            0
        )
        .failure
        .is_some()
    );
}

#[test]
fn literal_proportion_rational_formulas_verify() {
    for (proto, var) in [
        ("{frac({a},{b})=frac({c},{d})}", "d"),
        ("{frac({a},{x})=frac({b},{y})}", "y"),
        ("{frac({a},{b})=frac({x},{x+c})}", "x"),
        ("{frac({a},{x})=frac({b},{y})}", "x"),
    ] {
        let expr = parse_solve(proto);
        let opts = Opts::default().with_target_var(SymbolId::new(var));
        let sol = solve(&expr, &opts).unwrap_or_else(|e| panic!("{proto} for {var}: {e:?}"));
        assert!(verify(&sol).passed(), "{proto} for {var}");
    }
}

#[test]
fn rejects_omitted_negative_rhs_radical_and_sym_first_dup_root() {
    let (real, x) = (Domain::real(), SymbolId::new("x"));
    let prob = Expr::rel(
        RelOp::Eq,
        Expr::func(FuncKind::Sqrt, vec![Expr::sym("x")]),
        Expr::sym("a"),
    );
    let a2 = Expr::pow(Expr::sym("a"), Expr::int(2));
    let branch = ConditionalBranch::new(
        Condition::from_guards([Guard::new(RelOp::Ge, Expr::sym("a"))]),
        vec![step(
            "r",
            prob.clone(),
            Expr::rel(RelOp::Eq, Expr::sym("x"), a2.clone()),
            Obligation::RootIsolation { degree: 1 },
        )],
        root_set(vec![root(a2, 1)]),
        real.clone(),
        Confidence::Proved,
    );
    let ans = Answer::Conditional {
        branches: vec![branch],
    };
    let ctx = VerificationContext::new(&prob, Some(&x), &[], &real, Some(&ans));
    let s = step(
        "p",
        prob.clone(),
        prob.clone(),
        Obligation::ParametricCaseSplit,
    );
    assert!(verify_step(&ctx, &s, 0).failure.is_some());

    let quad = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![
            Expr::add(vec![Expr::sym("x"), Expr::int(-1)]),
            Expr::add(vec![Expr::sym("x"), Expr::int(-2)]),
        ]),
        Expr::int(0),
    );
    let pi = Expr::constant(MathConst::Pi);
    let sym_one = Expr::add(vec![
        Expr::int(1),
        pi.clone(),
        Expr::mul(vec![Expr::int(-1), pi]),
    ]);
    let dup = root_set(vec![root(sym_one, 1), root(Expr::int(1), 1)]);
    let q_ctx = VerificationContext::new(&quad, Some(&x), &[], &real, Some(&dup));
    let q_step = step(
        "d",
        quad.clone(),
        quad.clone(),
        Obligation::DomainFilter { discarded: vec![] },
    );
    assert!(verify_step(&q_ctx, &q_step, 0).failure.is_some());
}

#[test]
fn rejects_constant_undefined_summand_in_telescoping_sum() {
    let real = Domain::real();
    let bad_sum = Expr::Sum {
        body: Box::new(Expr::add(vec![Expr::ln(Expr::int(-1)), Expr::sym("a")])),
        var: SymbolId::new("k"),
        lower: Box::new(Expr::int(1)),
        upper: Box::new(Expr::sym("n")),
    };
    let s_ctx = VerificationContext::new(&bad_sum, None, &[], &real, None);
    let s_step = step(
        "bad_const_sum",
        bad_sum.clone(),
        Expr::mul(vec![Expr::sym("n"), Expr::sym("a")]),
        Obligation::SeriesCheck {
            kind: SeriesCheckKind::Telescoping,
        },
    );
    assert!(verify_step(&s_ctx, &s_step, 0).failure.is_some());
}

#[test]
fn complex_completing_square_rejects_ineq_and_forged_zero_product_roots() {
    let opts = Opts::new()
        .with_allow_complex(true)
        .with_method(math_core::MethodId::QuadraticCompletingSquare);
    assert!(solve(&parse_solve("{x^2+1>0}"), &opts).is_err());
    let sys = Expr::System(vec![parse_solve("{x+y=1}"), parse_solve("{x-y=1}")]);
    assert!(solve(&sys, &opts).is_err());

    let mut sol = solve(
        &parse_solve("{x^3-1=0}"),
        &Opts::new().with_allow_complex(true),
    )
    .unwrap();
    assert!(verify(&sol).passed());
    if let Answer::RootSet { roots, .. } = &mut sol.answer {
        roots[0].expr = Expr::int(42);
    }
    assert!(!verify(&sol).passed());
}
