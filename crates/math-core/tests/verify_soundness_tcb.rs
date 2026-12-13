//! TCB soundness regressions for parametric splits, trig bounds, matrices, series, and functions.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Bound, Condition, ConditionalBranch, Confidence, Constraint,
    ConvergenceVerdict, Domain, Expr, FuncKind, Guard, Interval, MatrixCheckKind, Obligation,
    Parity, RelOp, SeriesCheckKind, SeriesTestKind, Step, SymbolId,
};
use math_core::verify::fixtures::{
    expression_answer, function_analysis_answer, root, root_set, series_answer, step,
};
use math_core::verify::{VerificationContext, verify_step};

fn complex_domain() -> Domain {
    let mut domain = Domain::real();
    domain.base_set = BaseSet::Complex;
    domain
}

fn rejects(
    problem: &Expr,
    var: Option<&SymbolId>,
    domain: &Domain,
    answer: Option<&Answer>,
    s: Step,
) {
    let vars: Vec<SymbolId> = var.cloned().into_iter().collect();
    let ctx = VerificationContext::new(problem, var, &vars, domain, answer);
    assert!(
        verify_step(&ctx, &s, 0).failure.is_some(),
        "expected failure for {:?}",
        s.rule
    );
}

#[test]
fn rejects_parametric_domain_forgery_and_complex_fta_bypass() {
    let (x, a, real) = (SymbolId::new("x"), Expr::sym("a"), Domain::real());
    let prob = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::pow(Expr::sym("x"), Expr::int(2)),
            Expr::mul(vec![Expr::int(-1), a.clone()]),
        ]),
        Expr::int(0),
    );
    let (mut d0, mut d1) = (Domain::real(), Domain::real());
    d0.insert(Constraint::zero(a.clone()));
    d1.insert(Constraint::negative(a.clone()));
    let forged = Answer::Conditional {
        branches: vec![
            ConditionalBranch::new(
                Condition::from_guards([Guard::zero(a.clone())]),
                vec![],
                root_set(vec![root(Expr::int(0), 2)]),
                d0,
                Confidence::Proved,
            ),
            ConditionalBranch::new(
                Condition::from_guards([Guard::non_zero(a)]),
                vec![],
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                d1,
                Confidence::Proved,
            ),
        ],
    };
    rejects(
        &prob,
        Some(&x),
        &real,
        Some(&forged),
        step(
            "rev_impl",
            prob.clone(),
            prob.clone(),
            Obligation::ParametricCaseSplit,
        ),
    );
}

#[test]
fn rejects_complex_fta_bypass_via_parametric_case_split() {
    let (x, complex) = (SymbolId::new("x"), complex_domain());
    let x2p1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::int(1)]),
        Expr::int(0),
    );
    let fta_bypass = Answer::Conditional {
        branches: vec![ConditionalBranch::new(
            Condition::from_guards([]),
            vec![],
            Answer::NoSolution {
                base_set: BaseSet::Complex,
            },
            complex.clone(),
            Confidence::Proved,
        )],
    };
    rejects(
        &x2p1,
        Some(&x),
        &complex,
        Some(&fta_bypass),
        step(
            "fta_bypass",
            x2p1.clone(),
            x2p1.clone(),
            Obligation::ParametricCaseSplit,
        ),
    );
}

#[test]
fn rejects_trig_bound_complex_pow_and_incomplete_filter_forgeries() {
    let (x, real, complex) = (SymbolId::new("x"), Domain::real(), complex_domain());
    let sin_lt = Expr::rel(
        RelOp::Lt,
        Expr::func(FuncKind::Sin, vec![Expr::sym("x")]),
        Expr::int(0),
    );
    let nosol = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    rejects(
        &sin_lt,
        Some(&x),
        &real,
        Some(&nosol),
        step(
            "sin_lt",
            sin_lt.clone(),
            sin_lt.clone(),
            Obligation::NoSolutionProof,
        ),
    );

    let cube_rt = Expr::pow(Expr::pow(Expr::sym("z"), Expr::int(3)), Expr::rat(1, 3));
    rejects(
        &cube_rt,
        None,
        &complex,
        None,
        step(
            "complex_cbrt",
            cube_rt.clone(),
            Expr::sym("z"),
            Obligation::ExprIdentity,
        ),
    );

    let abs_eq = Expr::rel(
        RelOp::Eq,
        Expr::func(FuncKind::Abs, vec![Expr::sym("x")]),
        Expr::int(1),
    );
    let inc = root_set(vec![root(Expr::int(1), 1)]);
    rejects(
        &abs_eq,
        Some(&x),
        &real,
        Some(&inc),
        step(
            "inc_abs",
            abs_eq.clone(),
            abs_eq.clone(),
            Obligation::DomainFilter { discarded: vec![] },
        ),
    );
}

#[test]
fn rejects_matrix_unbound_args_rect_zero_power_and_complex_det_forgeries() {
    let (real, complex) = (Domain::real(), complex_domain());
    let zero_m = Expr::Matrix(vec![
        vec![Expr::int(0), Expr::int(0)],
        vec![Expr::int(0), Expr::int(0)],
    ]);
    let id_m = Expr::Matrix(vec![
        vec![Expr::int(1), Expr::int(0)],
        vec![Expr::int(0), Expr::int(1)],
    ]);
    let mut inv_s = step(
        "inv_args",
        zero_m.clone(),
        Expr::int(42),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Inverse,
        },
    );
    inv_s.args = vec![id_m.clone(), id_m];
    let a42 = expression_answer(Expr::int(42));
    rejects(&zero_m, None, &real, Some(&a42), inv_s);

    let rect0 = Expr::pow(
        Expr::Matrix(vec![vec![Expr::int(1), Expr::int(2)]]),
        Expr::int(0),
    );
    let id1 = Expr::Matrix(vec![vec![Expr::int(1)]]);
    let a_id1 = expression_answer(id1.clone());
    rejects(
        &rect0,
        None,
        &real,
        Some(&a_id1),
        step(
            "rect_pow0",
            rect0.clone(),
            id1,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Arithmetic,
            },
        ),
    );

    let det_c = Expr::Det(Box::new(Expr::Matrix(vec![vec![Expr::func(
        FuncKind::Sqrt,
        vec![Expr::pow(Expr::sym("z"), Expr::int(2))],
    )]])));
    let abs_z = Expr::func(FuncKind::Abs, vec![Expr::sym("z")]);
    let a_abs = expression_answer(abs_z.clone());
    rejects(
        &det_c,
        None,
        &complex,
        Some(&a_abs),
        step(
            "det_complex",
            det_c.clone(),
            abs_z,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Determinant,
            },
        ),
    );
}

#[test]
fn rejects_series_telescoping_power_interval_and_convergence_forgeries() {
    let (real, k, n) = (Domain::real(), SymbolId::new("k"), SymbolId::new("n"));
    let inf_k = Expr::sum(Expr::sym("k"), k.clone(), Expr::int(1), Expr::infinity());
    let claimed = Expr::mul(vec![
        Expr::rat(1, 2),
        Expr::sym("k"),
        Expr::add(vec![Expr::sym("k"), Expr::int(1)]),
    ]);
    let ans_k = expression_answer(claimed.clone());
    rejects(
        &inf_k,
        Some(&k),
        &real,
        Some(&ans_k),
        step(
            "inf_tele",
            inf_k.clone(),
            claimed,
            Obligation::SeriesCheck {
                kind: SeriesCheckKind::Telescoping,
            },
        ),
    );

    let pow_s = Expr::sum(
        Expr::pow(Expr::sym("x"), Expr::sym("n")),
        n.clone(),
        Expr::int(0),
        Expr::infinity(),
    );
    let forged_int = series_answer(
        ConvergenceVerdict::ConvergesAbsolutely,
        SeriesTestKind::RatioTest,
        Some(Expr::int(1)),
        Some(Interval::new(Bound::neg_inf(), Bound::pos_inf()).unwrap()),
        None,
    );
    rejects(
        &pow_s,
        Some(&n),
        &real,
        Some(&forged_int),
        step(
            "pow_int",
            pow_s.clone(),
            pow_s.clone(),
            Obligation::SeriesCheck {
                kind: SeriesCheckKind::PowerRadiusAndInterval,
            },
        ),
    );
}

#[test]
fn rejects_finite_sum_claiming_convergence_test_divergence() {
    let (real, n) = (Domain::real(), SymbolId::new("n"));
    let fin_h = Expr::sum(
        Expr::pow(Expr::sym("n"), Expr::int(-1)),
        n.clone(),
        Expr::int(1),
        Expr::int(5),
    );
    let div = series_answer(
        ConvergenceVerdict::Diverges,
        SeriesTestKind::PSeries,
        None,
        None,
        None,
    );
    rejects(
        &fin_h,
        Some(&n),
        &real,
        Some(&div),
        step(
            "fin_conv",
            fin_h.clone(),
            fin_h.clone(),
            Obligation::SeriesCheck {
                kind: SeriesCheckKind::ConvergenceTest,
            },
        ),
    );
}

#[test]
fn rejects_out_of_domain_intercepts_and_false_inflection_points() {
    let (real, x) = (Domain::real(), SymbolId::new("x"));
    let mut dom5 = Domain::real();
    dom5.insert(Constraint::non_negative(Expr::add(vec![
        Expr::sym("x"),
        Expr::int(-5),
    ])));
    let f11 = Expr::add(vec![
        Expr::pow(
            Expr::func(
                FuncKind::Sqrt,
                vec![Expr::add(vec![Expr::sym("x"), Expr::int(-5)])],
            ),
            Expr::int(2),
        ),
        Expr::int(5),
    ]);
    let a11 = function_analysis_answer(
        "x",
        dom5,
        vec![Expr::int(0)],
        Some(Expr::int(0)),
        Parity::Neither,
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
    );
    rejects(
        &f11,
        Some(&x),
        &real,
        Some(&a11),
        step(
            "ood_int",
            f11.clone(),
            f11.clone(),
            Obligation::FunctionAnalysisCheck,
        ),
    );
}

#[test]
fn rejects_false_inflection_point_on_quartic() {
    let (real, x) = (Domain::real(), SymbolId::new("x"));
    let x4 = Expr::pow(Expr::sym("x"), Expr::int(4));
    let a12 = function_analysis_answer(
        "x",
        real.clone(),
        vec![Expr::int(0)],
        Some(Expr::int(0)),
        Parity::Even,
        vec![],
        vec![],
        vec![],
        vec![Expr::int(0)],
        vec![],
    );
    rejects(
        &x4,
        Some(&x),
        &real,
        Some(&a12),
        step(
            "x4_infl",
            x4.clone(),
            x4.clone(),
            Obligation::FunctionAnalysisCheck,
        ),
    );
}

#[test]
fn rejects_nested_matrix_power_dos_and_abs_corner_inflection() {
    let (real, x) = (Domain::real(), SymbolId::new("x"));
    let a5 = Expr::Matrix(vec![vec![Expr::int(1); 5]; 5]);
    let nested = Expr::pow(Expr::pow(a5.clone(), Expr::int(16)), Expr::int(16));
    let ans5 = expression_answer(a5.clone());
    rejects(
        &nested,
        None,
        &real,
        Some(&ans5),
        step(
            "mat_dos",
            nested.clone(),
            a5,
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Arithmetic,
            },
        ),
    );

    let corner = Expr::add(vec![
        Expr::func(FuncKind::Abs, vec![Expr::sym("x")]),
        Expr::pow(Expr::sym("x"), Expr::int(3)),
    ]);
    let a_c = function_analysis_answer(
        "x",
        real.clone(),
        vec![Expr::int(0)],
        Some(Expr::int(0)),
        Parity::Neither,
        vec![],
        vec![Expr::int(0)],
        vec![],
        vec![Expr::int(0)],
        vec![],
    );
    rejects(
        &corner,
        Some(&x),
        &real,
        Some(&a_c),
        step(
            "abs_infl",
            corner.clone(),
            corner.clone(),
            Obligation::FunctionAnalysisCheck,
        ),
    );
}

#[test]
fn rejects_fabricated_domain_suppressing_y_intercept() {
    let (real, x) = (Domain::real(), SymbolId::new("x"));
    let x2p1 = Expr::add(vec![Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::int(1)]);
    let mut bad_dom = Domain::real();
    bad_dom.insert(Constraint::non_zero(Expr::sym("x")));
    let a_y = function_analysis_answer(
        "x",
        bad_dom,
        vec![],
        None,
        Parity::Even,
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
    );
    rejects(
        &x2p1,
        Some(&x),
        &real,
        Some(&a_y),
        step(
            "fab_y",
            x2p1.clone(),
            x2p1.clone(),
            Obligation::FunctionAnalysisCheck,
        ),
    );
}
