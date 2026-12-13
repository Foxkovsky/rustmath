//! Soundness and adversarial verification regressions across canon, parser,
//! solver engines, and the independent verifier TCB.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeSet;

use math_core::ast::{
    AnalysisMode, Answer, Bound, Constraint, ConvergenceVerdict, Domain, Expr, ExtremumKind,
    FuncKind, Interval, MathConst, MatrixCheckKind, Obligation, Opts, Parity, RelOp,
    SeriesCheckKind, SeriesTestKind, SymbolId,
};
use math_core::canon::canon;
use math_core::verify::fixtures::{
    expression_answer, function_analysis_answer, root, root_set, series_answer, step,
};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn parse_solve(proto: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(proto).unwrap()).unwrap()
}

#[test]
fn undefined_logs_and_radicals_never_fold_to_proved_values() {
    for proto in [
        r"{\e^(ln({-5}))}",
        r"{\e^(ln({0}))}",
        "{1^log({5},{1})}",
        "{(-2)^log({5},{-2})}",
        "{((-4)^frac({1},{2}))^2}",
    ] {
        let expr = parse_solve(proto);
        assert!(
            solve(&expr, &Opts::new()).is_err(),
            "{proto} must not solve to a proved real value"
        );
    }
    // Rational coefficient in log-sum must not drop its denominator.
    let log_sum = parse_solve(r"{\e^(frac({1},{2})*ln({4})+ln({2}))}");
    assert_ne!(canon(&log_sum).unwrap(), Expr::int(8));

    // `1/x^0` must preserve the `x != 0` domain guard.
    let sol = solve(&parse_solve("{1/x^0}"), &Opts::new()).unwrap();
    assert!(verify(&sol).passed());
    assert!(
        sol.domain
            .constraints
            .contains(&Constraint::non_zero(Expr::sym("x")))
    );
}

#[test]
fn verifier_rejects_forged_log_overwrite_rank_partition_and_prime_factor() {
    let real = Domain::real();

    // 1. Forged `(1/2)*ln(4) + 2*ln(2) = ln(4)` (ln(8) != ln(4)).
    let lhs = Expr::add(vec![
        Expr::mul(vec![Expr::rat(1, 2), Expr::ln(Expr::int(4))]),
        Expr::mul(vec![Expr::int(2), Expr::ln(Expr::int(2))]),
    ]);
    let rhs = Expr::ln(Expr::int(4));
    let log_ans = expression_answer(rhs.clone());
    let log_ctx = VerificationContext::new(&lhs, None, &[], &real, Some(&log_ans));
    let log_step = step("forged", lhs.clone(), rhs, Obligation::ExprIdentity);
    assert!(!verify_step(&log_ctx, &log_step, 0).passed());

    // 2. Forged rank 1 for an undecidable zero matrix `[[sin(1)^2 + cos(1)^2 - 1]]`.
    let trig_zero = Expr::add(vec![
        Expr::pow(Expr::func(FuncKind::Sin, vec![Expr::int(1)]), Expr::int(2)),
        Expr::pow(Expr::func(FuncKind::Cos, vec![Expr::int(1)]), Expr::int(2)),
        Expr::int(-1),
    ]);
    let mat = Expr::matrix(vec![vec![trig_zero]]);
    let rank_ans = expression_answer(Expr::int(1));
    let rank_ctx = VerificationContext::new(&mat, None, &[], &real, Some(&rank_ans));
    let rank_step = step(
        "forged_rank",
        mat.clone(),
        Expr::int(1),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
    );
    assert!(!verify_step(&rank_ctx, &rank_step, 0).passed());

    // 3. Forged parametric split dropping `a = 0` by stuffing `a != 0` into `solution.domain`.
    let mut forged_split = solve(
        &parse_solve("{a*x=1}"),
        &Opts::new().with_target_var(SymbolId::new("x")),
    )
    .unwrap();
    forged_split
        .domain
        .insert(Constraint::non_zero(Expr::sym("a")));
    if let Answer::Conditional { ref mut branches } = forged_split.answer {
        branches.retain(|branch| !branch.condition.to_string().contains("= 0"));
    }
    assert!(!verify(&forged_split).passed());

    // 4. Forged `prime_factor(6) -> (-1)*(-1)*2*3` must fail verification.
    let pf_in = Expr::func(FuncKind::PrimeFactor, vec![Expr::int(6)]);
    let pf_out = Expr::mul(vec![
        Expr::int(-1),
        Expr::int(-1),
        Expr::int(2),
        Expr::int(3),
    ]);
    let pf_ans = expression_answer(pf_out.clone());
    let pf_ctx = VerificationContext::new(&pf_in, None, &[], &real, Some(&pf_ans));
    let pf_step = step(
        "forged_pf",
        pf_in.clone(),
        pf_out,
        Obligation::NumberTheoryCheck,
    );
    assert!(!verify_step(&pf_ctx, &pf_step, 0).passed());
}

#[test]
fn function_analysis_parity_and_abs_corner_extrema_are_exact() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    for (proto, expected) in [
        ("{(x+1)^2}", Parity::Neither),
        ("{cos({x+1})}", Parity::Neither),
        ("{(x+1)*(x-1)}", Parity::Even),
        (r"{\e^x+\e^(-x)}", Parity::Even),
    ] {
        let sol = solve(&parse_solve(proto), &opts).unwrap();
        assert!(verify(&sol).passed(), "{proto}");
        let Answer::FunctionAnalysis(ref analysis) = sol.answer else {
            panic!("expected function analysis for {proto}");
        };
        assert_eq!(analysis.parity, expected, "{proto}");
    }
    let zero_x = solve(&parse_solve("{0*x}"), &opts).unwrap();
    assert!(verify(&zero_x).passed());
    let Answer::FunctionAnalysis(zero_x_ans) = zero_x.answer else {
        panic!("expected FunctionAnalysis");
    };
    assert!(matches!(zero_x_ans.parity, Parity::Even | Parity::Odd));

    let abs_sol = solve(&parse_solve("{abs({x})}"), &opts).unwrap();
    assert!(verify(&abs_sol).passed());
    let Answer::FunctionAnalysis(ref abs_an) = abs_sol.answer else {
        panic!("expected function analysis for abs(x)");
    };
    assert_eq!(abs_an.critical_points, vec![Expr::int(0)]);
    assert_eq!(abs_an.extrema.len(), 1);
    assert_eq!(abs_an.extrema[0].kind, ExtremumKind::LocalMin);
    assert_eq!(abs_an.extrema[0].x, Expr::int(0));
}

#[test]
fn radical_limits_use_exact_local_sign_and_check_nested_and_two_sided() {
    for invalid in [
        "{lim_right({x},{0},{root2({2000*x^2-x})})}",
        "{lim_right({x},{0},{root2({1+root2({-x})})})}",
        "{lim({x},{0},{root2({-x^2})})}",
    ] {
        assert!(
            solve(&parse_solve(invalid), &Opts::new()).is_err(),
            "{invalid} must be rejected outside real domain"
        );
    }
    let valid = solve(
        &parse_solve("{lim_right({x},{0},{root2({x-2000*x^2})})}"),
        &Opts::new(),
    )
    .unwrap();
    assert!(verify(&valid).passed());
    assert_eq!(valid.answer, Answer::Expr(Expr::int(0)));
}

#[test]
fn literal_formulas_prune_pi_zero_and_never_leak_sentinels() {
    let circle = solve(
        &parse_solve("{A=pi*r^2}"),
        &Opts::new().with_target_var(SymbolId::new("r")),
    )
    .unwrap();
    assert!(verify(&circle).passed());
    let Answer::Conditional { ref branches } = circle.answer else {
        panic!("expected conditional answer for A = pi*r^2");
    };
    assert_eq!(branches.len(), 3);
    for branch in branches {
        let text = branch.condition.to_string();
        assert!(!text.contains("pi = 0"), "impossible guard: {text}");
        assert!(!text.contains("pi != 0"), "redundant guard: {text}");
    }

    let linear = solve(
        &parse_solve("{frac({x},{pi})=y}"),
        &Opts::new().with_target_var(SymbolId::new("x")),
    )
    .unwrap();
    assert!(verify(&linear).passed());
    for constraint in &linear.domain.constraints {
        let rendered = format!("{constraint:?}");
        assert!(
            !rendered.contains("lit_pi"),
            "sentinel leaked into domain: {rendered}"
        );
    }
}

#[test]
fn trig_fallback_reciprocal_eq_complex_poles_series_and_mod_parser() {
    // Trig fallback preserves evaluation domain (not differentiability domain).
    let trig_abs = solve(&parse_solve("{sin({x})+abs({x})}"), &Opts::new()).unwrap();
    assert!(verify(&trig_abs).passed());
    assert!(trig_abs.domain.constraints.is_empty());

    let trig_sqrt = solve(&parse_solve("{sin({x})+root2({x})}"), &Opts::new()).unwrap();
    assert!(verify(&trig_sqrt).passed());
    assert_eq!(
        trig_sqrt.domain.constraints,
        BTreeSet::from([Constraint::non_negative(Expr::sym("x"))])
    );

    // Reciprocal trig equations drop pole families cleanly.
    for proto in ["{frac({1},{tan({x})})=0}", "{frac({1},{cot({x})})=0}"] {
        let sol = solve(&parse_solve(proto), &Opts::new()).unwrap();
        assert!(verify(&sol).passed(), "{proto}");
        assert!(matches!(sol.answer, Answer::NoSolution { .. }), "{proto}");
    }

    // Complex rational equations filter denominator poles.
    let complex_opts = Opts::new().with_allow_complex(true);
    for proto in ["{frac({x^2-1},{x-1})=2}", "{frac({(x^2+1)^2},{x^2+1})=0}"] {
        let sol = solve(&parse_solve(proto), &complex_opts).unwrap();
        assert!(verify(&sol).passed(), "{proto}");
        assert!(matches!(sol.answer, Answer::NoSolution { .. }), "{proto}");
    }

    // `x^8 - 16 = 0` factors completely under `--complex` into 8 roots.
    let octic = solve(&parse_solve("{x^8-16=0}"), &complex_opts).unwrap();
    assert!(verify(&octic).passed());
    let Answer::RootSet { ref roots, .. } = octic.answer else {
        panic!("expected root set for x^8 - 16 = 0");
    };
    assert_eq!(roots.len(), 8);

    // Series bit-budget overflow is not an undefined term; high-index canceled pole is rejected.
    let geo = solve(
        &parse_solve("{sigma_def({n},{1},{inf},{frac({1},{2})^(1024*n)})}"),
        &Opts::new(),
    )
    .unwrap();
    assert!(verify(&geo).passed());

    assert!(
        solve(
            &parse_solve("{sigma_def({n},{1},{inf},{frac({n-100},{(n-100)*n^2})})}"),
            &Opts::new()
        )
        .is_err()
    );
    let neg_odd_sq = solve(
        &parse_solve("{sigma_def({n},{1},{inf},{frac({-1},{(2*n-1)^2})})}"),
        &Opts::new(),
    );
    assert!(
        !matches!(
            neg_odd_sq,
            Err(math_core::ast::Unsupported::VerificationFailed { .. })
        ),
        "negative coefficient must never emit an unverifiable certificate: {neg_odd_sq:?}"
    );

    // Parser infix `mod` with parenthesized RHS and standalone `{mod}`.
    let mod_paren = solve(&parse_solve("{100 mod (3+4)}"), &Opts::new()).unwrap();
    assert!(verify(&mod_paren).passed());
    assert_eq!(mod_paren.answer, Answer::Expr(Expr::int(2)));
    let mod_neg = solve(&parse_solve("{10 mod (-3)}"), &Opts::new()).unwrap();
    assert!(verify(&mod_neg).passed());
    assert_eq!(mod_neg.answer, Answer::Expr(Expr::int(-2)));
    assert!(parse_protocol("{mod}").is_ok());
}

fn assert_step_rejected(
    problem: &Expr,
    var: Option<&SymbolId>,
    answer: &Answer,
    s: math_core::ast::Step,
) {
    let vars: Vec<SymbolId> = var.cloned().into_iter().collect();
    let real = Domain::real();
    let ctx = VerificationContext::new(problem, var, &vars, &real, Some(answer));
    assert!(verify_step(&ctx, &s, 0).failure.is_some(), "{:?}", s.rule);
}

#[test]
fn rejects_dependent_bound_telescoping_forgery() {
    let k = SymbolId::new("k");
    let dep = Expr::sum(
        Expr::mul(vec![
            Expr::sym("n"),
            Expr::add(vec![Expr::sym("k"), Expr::int(-1)]),
        ]),
        k.clone(),
        Expr::int(1),
        Expr::sym("n"),
    );
    let bad = Expr::mul(vec![
        Expr::rat(1, 3),
        Expr::add(vec![Expr::sym("n"), Expr::int(-1)]),
        Expr::sym("n"),
        Expr::add(vec![Expr::sym("n"), Expr::int(1)]),
    ]);
    assert_step_rejected(
        &dep,
        Some(&k),
        &expression_answer(bad.clone()),
        step(
            "dep_tele",
            dep.clone(),
            bad,
            Obligation::SeriesCheck {
                kind: SeriesCheckKind::Telescoping,
            },
        ),
    );
}

#[test]
fn rejects_nonrational_summand_pole_convergence_forgery() {
    let n = SymbolId::new("n");
    let pole = Expr::sum(
        Expr::mul(vec![
            Expr::pow(Expr::rat(1, 2), Expr::sym("n")),
            Expr::pow(
                Expr::add(vec![Expr::sym("n"), Expr::int(-3)]),
                Expr::int(-1),
            ),
        ]),
        n.clone(),
        Expr::int(1),
        Expr::infinity(),
    );
    let conv = series_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::RatioTest,
        None,
        None,
        None,
    );
    assert_step_rejected(
        &pole,
        Some(&n),
        &conv,
        step(
            "nonrat_pole",
            pole.clone(),
            pole.clone(),
            Obligation::SeriesCheck {
                kind: SeriesCheckKind::ConvergenceTest,
            },
        ),
    );
}

#[test]
fn rejects_zero_coeff_and_laurent_power_series_forgeries() {
    let n = SymbolId::new("n");
    let r1 = series_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::RatioTest,
        Some(Expr::int(1)),
        Some(Interval::new(Bound::open(Expr::int(-1)), Bound::open(Expr::int(1))).unwrap()),
        None,
    );
    for s in [
        Expr::sum(
            Expr::mul(vec![
                Expr::int(0),
                Expr::pow(Expr::sym("x"), Expr::sym("n")),
            ]),
            n.clone(),
            Expr::int(1),
            Expr::infinity(),
        ),
        Expr::sum(
            Expr::pow(
                Expr::sym("x"),
                Expr::add(vec![Expr::sym("n"), Expr::int(-1)]),
            ),
            n.clone(),
            Expr::int(0),
            Expr::infinity(),
        ),
    ] {
        assert_step_rejected(
            &s,
            Some(&n),
            &r1,
            step(
                "pow_edge",
                s.clone(),
                s.clone(),
                Obligation::SeriesCheck {
                    kind: SeriesCheckKind::PowerRadiusAndInterval,
                },
            ),
        );
    }
}

#[test]
fn rejects_duplicate_numeric_and_symbolic_root_completeness_forgery() {
    let x = SymbolId::new("x");
    let quad = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![
            Expr::add(vec![Expr::sym("x"), Expr::int(-1)]),
            Expr::add(vec![Expr::sym("x"), Expr::int(-2)]),
        ]),
        Expr::int(0),
    );
    let pi = Expr::constant(MathConst::Pi);
    let dup = root_set(vec![
        root(Expr::int(1), 1),
        root(
            Expr::add(vec![
                Expr::int(1),
                pi.clone(),
                Expr::mul(vec![Expr::int(-1), pi]),
            ]),
            1,
        ),
    ]);
    assert_step_rejected(
        &quad,
        Some(&x),
        &dup,
        step(
            "dup_root",
            quad.clone(),
            quad.clone(),
            Obligation::DomainFilter { discarded: vec![] },
        ),
    );
}

#[test]
fn enforces_exact_y_intercept_on_transcendental_domain_at_zero() {
    let (real, x) = (Domain::real(), SymbolId::new("x"));
    let arg = Expr::add(vec![Expr::sym("x"), Expr::constant(MathConst::E)]);
    let ln_xe = Expr::ln(arg.clone());
    let mut dom = Domain::real();
    dom.insert(Constraint::positive(arg));
    let f_step = step(
        "ln_xe",
        ln_xe.clone(),
        ln_xe.clone(),
        Obligation::FunctionAnalysisCheck,
    );
    let mk = |y| {
        function_analysis_answer(
            "x",
            dom.clone(),
            vec![],
            y,
            Parity::Neither,
            vec![],
            vec![],
            vec![],
            vec![],
            vec![],
        )
    };
    let (bad, good) = (mk(None), mk(Some(Expr::int(1))));
    assert!(
        verify_step(
            &VerificationContext::new(&ln_xe, Some(&x), &[], &real, Some(&bad)),
            &f_step,
            0
        )
        .failure
        .is_some()
    );
    assert!(
        verify_step(
            &VerificationContext::new(&ln_xe, Some(&x), &[], &real, Some(&good)),
            &f_step,
            0
        )
        .failure
        .is_none()
    );
}
