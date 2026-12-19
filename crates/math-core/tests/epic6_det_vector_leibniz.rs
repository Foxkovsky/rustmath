//! Epic 6 regression and negative TCB soundness tests:
//! determinant equations/inequalities, compound 3D vector algebra (`dot`/`cross`/norm),
//! and Leibniz integral differentiation.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MatrixCheckKind, MethodId, Obligation,
    Opts, RelOp, StepKind, SymbolId,
};
use math_core::verify::fixtures::{expression_answer, step};
use math_core::verify::{VerificationContext, verify, verify_step};
use math_core::{canon, parse_protocol, solve, to_expr_for_solve};

fn parse_expr(input: &str) -> Expr {
    to_expr_for_solve(
        &parse_protocol(input).unwrap_or_else(|e| panic!("parse failed `{input}`: {e:?}")),
    )
    .unwrap_or_else(|e| panic!("convert failed `{input}`: {e:?}"))
}

fn solve_proved(input: &str, opts: &Opts, min_steps: usize) -> math_core::Solution {
    let expr = parse_expr(input);
    let sol = solve(&expr, opts).unwrap_or_else(|e| panic!("solve failed `{input}`: {e:?}"));
    let rep = verify(&sol);
    assert!(rep.passed(), "verify failed `{input}`: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "input={input}");
    assert!(
        sol.steps.len() >= min_steps,
        "expected >= {min_steps} steps for `{input}`, got {}",
        sol.steps.len()
    );
    sol
}

#[test]
fn explicit_cross_expands_all_three_oriented_minors() {
    let input = "{cross({mat({mat_row({1},{2},{3})})},{mat({mat_row({4},{5},{6})})})}";
    let mut sol = solve_proved(input, &Opts::new(), 2);
    assert_eq!(sol.steps[0].rule.as_str(), "vector_cross_expand");
    let Expr::Matrix(rows) = &mut sol.steps[0].after else {
        panic!("missing coordinate expansion")
    };
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].len(), 3);
    assert!(rows[0].iter().all(|cell| matches!(cell, Expr::Add(_))));
    assert_eq!(
        sol.answer,
        Answer::Expr(Expr::matrix(vec![vec![
            Expr::int(-3),
            Expr::int(6),
            Expr::int(-3),
        ]]))
    );
    rows[0][1] = Expr::int(-6);
    sol.steps[1].before = sol.steps[0].after.clone();
    assert!(!verify(&sol).passed());
}

#[test]
fn epic6_determinant_equations_and_inequalities() {
    let s1 = solve_proved(
        r"{det({mat({mat_row({x},{x+1})},{mat_row({-4},{x+1})})})=0}",
        &Opts::new(),
        2,
    );
    assert!(matches!(
        s1.answer,
        Answer::RootSet { ref roots, completeness: Completeness::Complete } if roots.len() == 2
    ));

    let s2 = solve_proved(
        r"{det({mat({mat_row({cos({8x})},{-sin({5x})})},{mat_row({sin({8x})},{cos({5x})})})})=0}",
        &Opts::new(),
        2,
    );
    assert!(matches!(s2.answer, Answer::PeriodicSet { .. }));

    let s3 = solve_proved(
        r"{det({mat({mat_row({3},{x},{-x})},{mat_row({2},{-1},{3})},{mat_row({x+10},{1},{1})})})=0}",
        &Opts::new(),
        2,
    );
    assert!(matches!(
        s3.answer,
        Answer::RootSet { ref roots, completeness: Completeness::Complete } if roots.len() == 2
    ));

    let s4 = solve_proved(
        r"{det({mat({mat_row({3},{-2},{1})},{mat_row({1},{x},{-2})},{mat_row({-1},{2},{-1})})})<0}",
        &Opts::new(),
        2,
    );
    assert!(matches!(s4.answer, Answer::IntervalSet { .. }));
}

#[test]
fn epic6_compound_3d_vector_algebra_and_legacy_compat() {
    let u = r"mat({mat_row({4},{-2},{-4})})";
    let v = r"mat({mat_row({6},{-3},{2})})";
    let s_dot = solve_proved(
        &format!("{{dot({{2*{u}-3*{v}}},{{{u}+2*{v}}})}}"),
        &Opts::new(),
        2,
    );
    assert_eq!(s_dot.answer, Answer::Expr(Expr::int(-200)));

    let s_dot_forced = solve_proved(
        &format!("{{dot({{2*{u}-3*{v}}},{{{u}+2*{v}}})}}"),
        &Opts::new().with_method(MethodId::VectorOps),
        2,
    );
    assert_eq!(s_dot_forced.answer, Answer::Expr(Expr::int(-200)));

    let s_norm_sq = solve_proved(&format!("{{abs({{{u}-{v}}})^2}}"), &Opts::new(), 2);
    assert_eq!(s_norm_sq.answer, Answer::Expr(Expr::int(41)));

    let s_norm = solve_proved(&format!("{{abs({{2*{u}-3*{v}}})}}"), &Opts::new(), 2);
    assert_eq!(s_norm.answer, Answer::Expr(parse_expr(r"{root2({321})}")));

    let u3 = r"mat({mat_row({3},{-1},{2})})";
    let v3 = r"mat({mat_row({1},{2},{-1})})";
    let s_cross = solve_proved(
        &format!("{{cross({{2*{u3}+{v3}}},{{{v3}}})}}"),
        &Opts::new(),
        2,
    );
    assert_eq!(
        s_cross.answer,
        Answer::Expr(canon(&parse_expr(r"{mat({mat_row({-6},{10},{14})})}")).unwrap())
    );

    let u4 = r"mat({mat_row({2},{1},{-3})})";
    let v4 = r"mat({mat_row({3},{0},{-2})})";
    let w4 = r"mat({mat_row({1},{-1},{1})})";
    let s_triple = solve_proved(
        &format!("{{cross({{{u4}}},{{{v4}}})+cross({{{u4}}},{{cross({{{u4}}},{{{w4}}})}})}}"),
        &Opts::new(),
        2,
    );
    assert_eq!(
        s_triple.answer,
        Answer::Expr(canon(&parse_expr(r"{mat({mat_row({-20},{7},{-11})})}")).unwrap())
    );

    // Legacy shape-based 1x3 * 1x3 dot product remains backward compatible.
    let legacy = solve_proved(
        r"{mat({mat_row({1},{2},{3})})*mat({mat_row({4},{5},{6})})}",
        &Opts::new().with_method(MethodId::VectorOps),
        1,
    );
    assert_eq!(legacy.answer, Answer::Expr(Expr::int(32)));
}

#[test]
fn epic6_leibniz_integral_rule() {
    let s1 = solve_proved(
        r"{derivation_diff({x},{integral_def({0},{x^2},{sin({t})},{t})})}",
        &Opts::new(),
        1,
    );
    assert_eq!(
        s1.answer,
        Answer::Expr(canon(&parse_expr(r"{2*x*sin({x^2})}")).unwrap())
    );

    let s2 = solve_proved(
        r"{derivation_diff({x},{integral_def({x},{x^3},{cos({t^2})},{t})})}",
        &Opts::new(),
        2,
    );
    assert_eq!(
        s2.answer,
        Answer::Expr(canon(&parse_expr(r"{3*x^2*cos({x^6})-cos({x^2})}")).unwrap())
    );

    let s3 = solve_proved(
        r"{derivation_diff({x},{integral_def({0},{1},{t^2},{t})})}",
        &Opts::new(),
        1,
    );
    assert_eq!(s3.answer, Answer::Expr(Expr::int(0)));

    // Free differentiation var inside integrand or infinite bound must fail closed.
    let bad_param = parse_expr(r"{derivation_diff({x},{integral_def({0},{x},{x*t},{t})})}");
    assert!(solve(&bad_param, &Opts::new()).is_err());
    let bad_inf = parse_expr(r"{derivation_diff({x},{integral_def({0},{\infty},{t},{t})})}");
    assert!(solve(&bad_inf, &Opts::new()).is_err());

    // C4: Divergent / nowhere-real / discontinuous Leibniz integrands must fail closed.
    let bad_div = parse_expr(r"{derivation_diff({x},{integral_def({0},{x},{frac({1},{t})},{t})})}");
    assert!(solve(&bad_div, &Opts::new()).is_err());
    let bad_disc = parse_expr(r"{derivation_diff({x},{integral_def({0},{x},{floor({t})},{t})})}");
    assert!(solve(&bad_disc, &Opts::new()).is_err());
}

#[test]
fn epic6_audit_soundness_regressions() {
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;

    // C1: Determinant expansion must not erase intrinsic matrix-entry domain poles.
    let pole_det =
        parse_expr(r"{det({mat({mat_row({x-1},{frac({1},{x-5})})},{mat_row({0},{1})})})>0}");
    let mut dom_with_pole = Domain::real();
    dom_with_pole.insert(math_core::ast::Constraint::non_zero(parse_expr(r"{x-5}")));
    let st_c1 = step(
        "matrix_det_eval",
        pole_det.clone(),
        parse_expr(r"{x-1>0}"),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    let ctx_c1 = VerificationContext::new(&pole_det, None, &[], &dom_with_pole, None);
    assert!(verify_step(&ctx_c1, &st_c1, 0).failure.is_some());

    // C4: Complex Leibniz integral with non-holomorphic abs(t) must be rejected.
    let cplx_leib = parse_expr(r"{derivation_diff({z},{integral_def({0},{z},{abs({t})},{t})})}");
    let z = SymbolId::new("z");
    let st_c4 = step(
        "deriv_chain",
        cplx_leib.clone(),
        parse_expr(r"{abs({z})}"),
        Obligation::DerivativeCheck,
    );
    let ctx_c4 = VerificationContext::new(&cplx_leib, Some(&z), &[], &complex_dom, None);
    assert!(verify_step(&ctx_c4, &st_c4, 0).failure.is_some());

    // C6: Legacy literal vector norm |v| must reject BaseSet::Complex.
    let vec_norm = parse_expr(r"{abs({mat({mat_row({x},{y})})})}");
    let st_c6 = step(
        "vector_ops_eval",
        vec_norm.clone(),
        parse_expr(r"{root2({x^2+y^2})}"),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::VectorNorm,
        },
    );
    let ctx_c6 = VerificationContext::new(&vec_norm, None, &[], &complex_dom, None);
    assert!(verify_step(&ctx_c6, &st_c6, 0).failure.is_some());

    // M3: sin(8x)cos(5x) - sin(5x)cos(8x) = 0 determinant contracts to sin(3x) = 0.
    let s_sin = solve_proved(
        r"{det({mat({mat_row({sin({8x})},{sin({5x})})},{mat_row({cos({8x})},{cos({5x})})})})=0}",
        &Opts::new(),
        2,
    );
    assert!(matches!(s_sin.answer, Answer::PeriodicSet { .. }));

    // M4: Forced --method vector_ops accepts nested norm-squared expression.
    let s_m4 = solve_proved(
        r"{abs({2*mat({mat_row({1},{2},{3})})})^2}",
        &Opts::new().with_method(MethodId::VectorOps),
        2,
    );
    assert_eq!(s_m4.answer, Answer::Expr(Expr::int(56)));
}

#[test]
fn epic6_rejects_forged_det_relation_steps() {
    let real_dom = Domain::real();
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;

    // Forged determinant relation expansion (wrong polynomial & mismatched RelOp).
    let det_eq = parse_expr(r"{det({mat({mat_row({x},{x+1})},{mat_row({-4},{x+1})})})=0}");
    let bad_rel = parse_expr(r"{x^2+5*x+3=0}");
    let st_det = step(
        "matrix_det_eval",
        det_eq.clone(),
        bad_rel,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    let ctx_det = VerificationContext::new(&det_eq, None, &[], &real_dom, None);
    assert!(verify_step(&ctx_det, &st_det, 0).failure.is_some());

    let mismatched_op = Expr::rel(RelOp::Lt, parse_expr(r"{x^2+5*x+4}"), Expr::int(0));
    let st_op = step(
        "matrix_det_eval",
        det_eq.clone(),
        mismatched_op,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    assert!(verify_step(&ctx_det, &st_op, 0).failure.is_some());

    // Real trig det contraction must NOT pass under BaseSet::Complex.
    let trig_det = parse_expr(
        r"{det({mat({mat_row({cos({8x})},{-sin({5x})})},{mat_row({sin({8x})},{cos({5x})})})})=0}",
    );
    let st_trig = step(
        "matrix_det_eval",
        trig_det.clone(),
        parse_expr(r"{cos({3x})=0}"),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    let ctx_cplx = VerificationContext::new(&trig_det, None, &[], &complex_dom, None);
    assert!(verify_step(&ctx_cplx, &st_trig, 0).failure.is_some());
}

#[test]
fn epic6_rejects_forged_vector_and_leibniz_steps() {
    let real_dom = Domain::real();

    // Forged compound vector dot product.
    let dot_prob =
        parse_expr(r"{dot({mat({mat_row({1},{2},{3})})},{mat({mat_row({4},{5},{6})})})}");
    let bad_dot = step(
        "vector_ops_eval",
        dot_prob.clone(),
        Expr::int(31),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::VectorDot,
        },
    );
    let bad_ans = expression_answer(Expr::int(31));
    let ctx_dot = VerificationContext::new(&dot_prob, None, &[], &real_dom, Some(&bad_ans));
    assert!(verify_step(&ctx_dot, &bad_dot, 0).failure.is_some());

    // Forged Leibniz derivative missing chain factor g'(x) = 2x.
    let leib = parse_expr(r"{derivation_diff({x},{integral_def({0},{x^2},{sin({t})},{t})})}");
    let var = SymbolId::new("x");
    let mut bad_leib = step(
        "deriv_chain",
        leib.clone(),
        parse_expr(r"{sin({x^2})}"),
        Obligation::DerivativeCheck,
    );
    bad_leib.kind = StepKind::Transform;
    let ctx_leib = VerificationContext::new(&leib, Some(&var), &[], &real_dom, None);
    assert!(verify_step(&ctx_leib, &bad_leib, 0).failure.is_some());
}

#[test]
fn leibniz_requires_real_integrands_and_bounds() {
    let domain = Domain::real();
    let x = SymbolId::new("x");
    for (body, claimed) in [
        ("asin({2})", "asin({2})"),
        ("acosh({0})", "acosh({0})"),
        ("atanh({1})", "atanh({1})"),
        ("root({t},{3})", "root({x},{3})"),
        ("root({0},{3})", "root({0},{3})"),
        ("root({-2},{t^2})", "root({-2},{x^2})"),
        ("frac({1},{t})", "frac({1},{x})"),
    ] {
        let input =
            r"{derivation_diff({x},{integral_def({-1},{x},{BODY},{t})})}".replace("BODY", body);
        let expr = parse_expr(&input);
        let ctx = VerificationContext::new(&expr, Some(&x), &[], &domain, None);
        let forged = step(
            "deriv_chain",
            expr.clone(),
            parse_expr(&format!("{{{claimed}}}")),
            Obligation::DerivativeCheck,
        );
        assert!(verify_step(&ctx, &forged, 0).failure.is_some(), "{body}");
        assert!(
            matches!(
                solve(&expr, &Opts::new()),
                Err(math_core::ast::Unsupported::OutOfScope(_))
            ),
            "{body}"
        );
    }
    let bad = parse_expr(r"{derivation_diff({x},{integral_def({asin({2})},{x},{t},{t})})}");
    assert!(solve(&bad, &Opts::new()).is_err());
    solve_proved(
        r"{derivation_diff({x},{integral_def({0},{x},{asin({1})},{t})})}",
        &Opts::new(),
        1,
    );
}

#[test]
fn determinant_expansion_cannot_cancel_undefined_entries() {
    for entry in ["asin({2})", "tan({asin({1})})", "acosh({0})"] {
        let input =
            r"{det({mat({mat_row({x-1},{ENTRY})},{mat_row({0},{1})})})=0}".replace("ENTRY", entry);
        assert!(solve(&parse_expr(&input), &Opts::new()).is_err(), "{entry}");
    }
}
