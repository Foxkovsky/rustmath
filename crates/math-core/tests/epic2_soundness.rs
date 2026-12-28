//! Regression and TCB-soundness tests for all 39 Epic 2 discrepancy cases
//! (2A derivatives/simplification, 2B non-smooth analysis, 2C integrals, 2D complex/matrices).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, BaseSet, Completeness, Confidence, DivergenceKind, Domain, Expr,
    MatrixCheckKind, MethodId, Obligation, Opts, RuleId, Step, Unsupported,
};
use math_core::verify::fixtures::{root, root_set};
use math_core::verify::{VerificationContext, verify, verify_step};
use math_core::{parse_protocol, solve, to_expr_for_solve};

fn parse_expr(input: &str) -> Expr {
    let node = parse_protocol(input).unwrap_or_else(|e| panic!("parse failed for {input}: {e}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr failed for {input}: {e:?}"))
}

fn assert_verified_solve(input: &str, opts: &Opts) -> Answer {
    let expr = parse_expr(input);
    let sol = solve(&expr, opts).unwrap_or_else(|e| panic!("solve failed for {input}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verify failed for {input}: {report:?}");
    sol.answer
}

#[test]
fn epic_2a_derivatives_gradients_and_simplification() {
    let solved_cases = [
        "{derivation_diff({x},{frac({a},{root({3},{x^3})})+frac({root({3},{x^2})},{b})})}",
        "{derivation_diff({x},{asin({frac({1},{abs({x})})})})}",
        "{derivation_diff({x},{frac({x^2},{1-x}) root({3},{frac({3-x},{(3+x)^2})})})}",
        "{derivation_diff({x},{(frac({1},{x}))^(frac({1},{x}))})}",
        "{derivation_diff({x},{frac({ln({3})*sin({x})+cos({x})},{3^x})})}",
        "{derivation_diff({x},{asin({2^x})})}",
        "{grad({(frac({y},{x}))^z},{x},{y},{z})}",
        "{ln({root2({frac({1+x^2},{1-x^2})})})}",
        "{2^root2({(sin({x}))^2})}",
        "{ln({x})*log({x},{10})-ln({a})*log({x},{a})}",
        "{\\e^root2({ln({a x^2+b x+c})})}",
        "{frac({(ln({x}))^x},{x^(ln({x}))})}",
        "{frac({1},{(cos({m x}))^m})}",
        "{log({sin({2\\pi x+frac({\\pi},{2})})},{2})}",
        "{log({\\e},{x})}",
    ];
    let opts = Opts::new();
    for input in solved_cases {
        let _ = assert_verified_solve(input, &opts);
    }

    // Ambiguous symbolic exponent/root parity cases fail closed cleanly with NeedsAssumption.
    for input in ["{root({m+n},{(1-x)^m*(1+x)^n})}", "{ln({(ln({m x}))^m})}"] {
        let expr = parse_expr(input);
        let err = solve(&expr, &opts).expect_err("expected fail-closed NeedsAssumption");
        assert!(
            matches!(err, Unsupported::NeedsAssumption { .. }),
            "expected NeedsAssumption for {input}, got {err:?}"
        );
    }
}

#[test]
fn epic_2b_non_smooth_and_transcendental_function_analysis() {
    let cases = [
        "{root({3},{(x+1)^2})+root({3},{(x-1)^2})}",
        "{frac({root2({abs({x^2-3})})},{x})}",
        "{root({3},{abs({x^2-1})})}",
        "{root2({(abs({x^2-2}))^3})}",
        "{frac({x},{2})+acot({x})}",
        "{x^(frac({1},{x}))}",
        "{(1+x)^(frac({1},{x}))}",
    ];
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    for input in cases {
        let ans = assert_verified_solve(input, &opts);
        assert!(
            matches!(&ans, Answer::FunctionAnalysis(a) if !a.graph_samples.is_empty()),
            "expected FunctionAnalysis for {input}, got {ans:?}"
        );
    }
}

#[test]
fn epic_2c_definite_improper_and_indefinite_integrals() {
    let convergent = [
        "{integral_def({1},{8},{frac({2+5 root({3},{x})},{x^3})},{x})}",
        "{integral_def({frac({3},{4})},{2},{frac({1},{root2({2+3x-2x^2})})},{x})}",
        "{integral_def({\\e},{+\\infty},{frac({1},{x*(ln({x}))^3})},{x})}",
        "{integral_def({0},{+\\infty},{\\e^(-2x) cos({x})},{x})}",
        "{integral_def({0},{2},{frac({x},{(x^2-1)^(frac({4},{5}))})},{x})}",
        "{integral_def({0},{1},{frac({ln({x})},{root2({x})})},{x})}",
        "{integral({(a^(frac({1},{3}))+x^(frac({1},{3})))^3},{x})}",
        "{integral({frac({ln({x})},{root({3},{x})})},{x})}",
    ];
    let opts = Opts::new();
    for input in convergent {
        let ans = assert_verified_solve(input, &opts);
        assert!(
            matches!(ans, Answer::Expr(_) | Answer::Antiderivative { .. }),
            "expected Expr or Antiderivative answer for {input}, got {ans:?}"
        );
    }

    let div = assert_verified_solve(
        "{integral_def({1},{\\e},{frac({1},{x*(ln({x}))^3})},{x})}",
        &opts,
    );
    assert!(
        matches!(
            div,
            Answer::Diverges {
                kind: DivergenceKind::PosInfinity
            }
        ),
        "expected PosInfinity divergence, got {div:?}"
    );
}

#[test]
fn epic_2d_complex_matrices_parametric_rank_and_roots() {
    let default_opts = Opts::new();
    let complex_opts = Opts::new().with_allow_complex(true);

    for det_input in [
        "{det({mat({mat_row({a+b \\i},{b})},{mat_row({2a},{a-b \\i})})})}",
        "{det({mat({mat_row({cos({α})+\\i sin({α})},{1})},{mat_row({1},{cos({α})-\\i sin({α})})})})}",
    ] {
        let _ = assert_verified_solve(det_input, &default_opts);
        let _ = assert_verified_solve(det_input, &complex_opts);
    }

    let complex_rank = Opts::new()
        .with_allow_complex(true)
        .with_method(MethodId::MatrixRank);
    let rank_ans = assert_verified_solve(
        "{mat({mat_row({1+\\i},{1-\\i},{2+3\\i})},{mat_row({\\i},{1},{2})},{mat_row({1-\\i},{-1-\\i},{3-2\\i})},{mat_row({4},{-4\\i},{10+2\\i})})}",
        &complex_rank,
    );
    assert_eq!(rank_ans, Answer::Expr(Expr::int(2)));

    let rank_opts = Opts::new().with_method(MethodId::MatrixRank);
    let rank_answer = assert_verified_solve(
        "{mat({mat_row({3},{1},{1},{4})},{mat_row({λ},{4},{10},{1})},{mat_row({1},{7},{17},{3})},{mat_row({2},{2},{4},{3})})}",
        &rank_opts,
    );
    assert!(matches!(rank_answer,Answer::Conditional{branches} if branches.len()==2));
    // The minor of columns 1,3,4 is λ²+1. The roots -5 and 3 of
    // columns 1,2,3 do not lower the rank anywhere on the real line.
    let constant = assert_verified_solve(
        "{mat({mat_row({1},{λ},{-1},{2})},{mat_row({2},{-1},{λ},{5})},{mat_row({1},{10},{-6},{λ})})}",
        &rank_opts,
    );
    assert_eq!(constant, Answer::Expr(Expr::int(3)));

    let root_ans = assert_verified_solve("{root({4},{-1})}", &complex_opts);
    let Answer::RootSet {
        roots,
        completeness,
    } = root_ans
    else {
        panic!("expected RootSet for root(4, -1), got {root_ans:?}");
    };
    assert_eq!(roots.len(), 4);
    assert_eq!(completeness, Completeness::Complete);
}

#[test]
fn epic_2_negative_tcb_soundness_rejects_forgeries() {
    // 1. Forged De Moivre root set with duplicate roots must be rejected.
    let problem = parse_expr("{root({4},{-1})}");
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;
    let forged_roots = root_set(vec![
        root(Expr::int(1), 1),
        root(Expr::int(-1), 1),
        root(Expr::int(1), 1),
        root(Expr::int(-1), 1),
    ]);
    let ctx = VerificationContext::new(&problem, None, &[], &complex_dom, Some(&forged_roots));
    let step = Step::conclusion(
        RuleId::new("complex_arith_eval"),
        problem.clone(),
        problem.clone(),
        Obligation::ComplexIdentity { check_polar: false },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(verify_step(&ctx, &step, 0).failure.is_some());

    // 2. Forged unconditional rank=1 on [[a, 0], [0, 0]] without `a != 0` must be rejected.
    let mat = parse_expr("{mat({mat_row({a},{0})},{mat_row({0},{0})})}");
    let one = Answer::Expr(Expr::int(1));
    let real = Domain::real();
    let r_ctx = VerificationContext::new(&mat, None, &[], &real, Some(&one));
    let r_step = Step::conclusion(
        RuleId::new("matrix_rank_eval"),
        mat.clone(),
        Expr::int(1),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Rank,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(verify_step(&r_ctx, &r_step, 0).failure.is_some());

    // 3. Forged finite answer for divergent improper integral WITH real primitive witness must be rejected.
    let div_prob = parse_expr("{integral_def({1},{\\e},{frac({1},{x*(ln({x}))^3})},{x})}");
    let real_prim = parse_expr("{frac({-1},{2*(ln({x}))^2})}");
    let fake_val = Answer::Expr(Expr::int(1));
    let i_ctx = VerificationContext::new(&div_prob, None, &[], &real, Some(&fake_val));
    let i_step = Step::conclusion(
        RuleId::new("integrate_improper"),
        div_prob.clone(),
        Expr::int(1),
        Obligation::DefiniteIntegralCheck,
        Confidence::Proved,
        vec![real_prim],
    );
    assert!(verify_step(&i_ctx, &i_step, 0).failure.is_some());
}

#[test]
fn epic_2_negative_tcb_complex_and_row_op_rejects_forgeries() {
    let real = Domain::real();
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;

    // 4. Real-only identity `|z|^2 == z^2` must NOT certify under BaseSet::Complex.
    let abs_sq = parse_expr("{(abs({z}))^2}");
    let z_sq = parse_expr("{z^2}");
    let c_id_ans = Answer::Expr(z_sq.clone());
    let c_id_ctx = VerificationContext::new(&abs_sq, None, &[], &complex_dom, Some(&c_id_ans));
    let c_id_step = Step::conclusion(
        RuleId::new("expr_simplify"),
        abs_sq.clone(),
        z_sq,
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    );
    assert!(verify_step(&c_id_ctx, &c_id_step, 0).failure.is_some());

    // 5. Forged symbolic RowOp dividing by unguarded pivot `a` in `[[a, 0], [0, 1]]` must be rejected.
    let sym_mat = parse_expr("{mat({mat_row({a},{0})},{mat_row({0},{1})})}");
    let eye = parse_expr("{mat({mat_row({1},{0})},{mat_row({0},{1})})}");
    let row_ctx = VerificationContext::new(&sym_mat, None, &[], &real, None);
    let forged_row = Step::transform(
        RuleId::new("matrix_row_op"),
        sym_mat.clone(),
        eye,
        Obligation::MatrixStep {
            kind: math_core::ast::MatrixStepKind::RowOp,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(verify_step(&row_ctx, &forged_row, 0).failure.is_some());
}

#[test]
fn epic_2_demoivre_mixed_roots_and_forged_multiplicity() {
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;

    // 6. Mixed rectangular + polar-trig De Moivre root set `root(5, i)` verifies cleanly,
    //    while forged multiplicity != 1 on `root(4, -1)` is rejected.
    let complex_opts = Opts::new().with_allow_complex(true);
    let mixed = assert_verified_solve("{root({5},{\\i})}", &complex_opts);
    assert!(matches!(
        mixed,
        Answer::RootSet { ref roots, completeness: Completeness::Complete } if roots.len() == 5
    ));
    let sqrt_i = parse_expr("{root({4},{-1})}");
    let bad_mult = root_set(vec![
        root(
            parse_expr("{frac({root2({2})},{2})+frac({root2({2})},{2})*\\i}"),
            2,
        ),
        root(
            parse_expr("{-frac({root2({2})},{2})+frac({root2({2})},{2})*\\i}"),
            1,
        ),
        root(
            parse_expr("{-frac({root2({2})},{2})-frac({root2({2})},{2})*\\i}"),
            1,
        ),
        root(
            parse_expr("{frac({root2({2})},{2})-frac({root2({2})},{2})*\\i}"),
            1,
        ),
    ]);
    let m_ctx = VerificationContext::new(&sqrt_i, None, &[], &complex_dom, Some(&bad_mult));
    let m_step = Step::conclusion(
        RuleId::new("complex_arith_eval"),
        sqrt_i.clone(),
        sqrt_i.clone(),
        Obligation::ComplexIdentity { check_polar: false },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(verify_step(&m_ctx, &m_step, 0).failure.is_some());
}

#[test]
fn variable_power_graph_respects_domain_and_scale() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    let Answer::FunctionAnalysis(a) = assert_verified_solve("{x^(frac({1},{x}))}", &opts) else {
        panic!("missing function analysis");
    };
    let samples = a.graph_samples.iter().flatten();
    assert!(samples.clone().all(|&(x, _)| x > 0));
    let &(_, y) = samples.into_iter().find(|&&(x, _)| x == 1_250_000).unwrap();
    assert!((y - 1_195_441).abs() <= 10, "{y}");
}
