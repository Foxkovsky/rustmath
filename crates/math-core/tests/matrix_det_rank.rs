//! Regression and TCB soundness tests for symbolic, 4x4/5x5 and trigonometric
//! determinants plus distinct row-operation descriptions.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Domain, Expr, FuncKind, MatrixCheckKind, MethodId, Obligation, Opts, StepKind,
};
use math_core::verify::fixtures::{expression_answer, step};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}

fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(i).collect())
            .collect(),
    )
}

fn sym(name: &str) -> Expr {
    Expr::sym(name)
}

fn answer(problem: &Expr) -> (Expr, usize) {
    let solution = solve(problem, &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "verify failed for {problem}");
    let value = match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    };
    (value, solution.steps.len())
}

#[test]
fn two_by_two_symbolic_determinant_simplifies() {
    let (a, b) = (sym("a"), sym("b"));
    let matrix = Expr::matrix(vec![
        vec![
            Expr::add(vec![a.clone(), b.clone()]),
            Expr::add(vec![a.clone(), Expr::mul(vec![i(-1), b.clone()])]),
        ],
        vec![
            Expr::add(vec![a.clone(), Expr::mul(vec![i(-1), b.clone()])]),
            Expr::add(vec![a.clone(), b.clone()]),
        ],
    ]);
    let (value, steps) = answer(&Expr::det(matrix));
    assert!(steps >= 2, "expected cofactor expansion plus evaluation");
    assert_eq!(value.to_string(), Expr::mul(vec![i(4), a, b]).to_string());
}

#[test]
fn three_by_three_symbolic_determinant_simplifies_to_zero() {
    let (x, y, z) = (sym("x"), sym("y"), sym("z"));
    let sum = |l: &Expr, r: &Expr| Expr::add(vec![l.clone(), r.clone()]);
    let matrix = Expr::matrix(vec![
        vec![sum(&x, &y), z.clone(), i(1)],
        vec![sum(&y, &z), x.clone(), i(1)],
        vec![sum(&z, &x), y.clone(), i(1)],
    ]);
    let (value, steps) = answer(&Expr::det(matrix));
    assert!(steps >= 2, "expected cofactor expansion plus evaluation");
    assert_eq!(value, i(0), "got {value}");
}

#[test]
fn four_by_four_and_five_by_five_determinants_expand_and_verify() {
    let m4 = mat(vec![
        vec![2, 3, -3, 4],
        vec![2, 1, -1, 2],
        vec![6, 2, 1, 0],
        vec![2, 3, 0, -5],
    ]);
    let sol4 = solve(&Expr::det(m4), &Opts::new()).unwrap();
    assert!(verify(&sol4).passed());
    assert_eq!(sol4.answer, Answer::Expr(i(48)));
    assert!(
        sol4.steps
            .iter()
            .any(|s| { s.kind == StepKind::Transform && s.rule.as_str() == "matrix_det_expand" })
    );

    let m5 = mat(vec![
        vec![2, 1, 1, 1, 1],
        vec![1, 3, 1, 1, 1],
        vec![1, 1, 4, 1, 1],
        vec![1, 1, 1, 5, 1],
        vec![1, 1, 1, 1, 6],
    ]);
    let (val5, steps5) = answer(&Expr::det(m5));
    assert_eq!(val5, i(394));
    assert!(steps5 >= 2);
}

#[test]
fn odd_sparse_and_zero_row_four_by_four_determinants_verify() {
    // Odd row (row 1) has three zeros and one nonzero entry -> exercises (-1)^(1 + col) and 1-term cofactor.
    let sparse_odd = mat(vec![
        vec![1, 2, 3, 4],
        vec![0, 0, 5, 0],
        vec![2, 0, 1, 3],
        vec![1, 4, 0, 2],
    ]);
    let (val_sparse, steps_sparse) = answer(&Expr::det(sparse_odd));
    assert_eq!(val_sparse, i(-90));
    assert!(steps_sparse >= 2);

    // All-zero row hits zero_row_detail fallback cleanly.
    let zero_row = mat(vec![
        vec![1, 2, 3, 4],
        vec![0, 0, 0, 0],
        vec![5, 6, 7, 8],
        vec![9, 1, 2, 3],
    ]);
    let zero_sol = solve(&Expr::det(zero_row), &Opts::new()).unwrap();
    assert!(verify(&zero_sol).passed());
    assert_eq!(zero_sol.answer, Answer::Expr(i(0)));
    assert!(zero_sol.steps.last().is_some_and(|s| s.detail.is_some()));
}

#[test]
fn consecutive_row_operations_have_distinct_columns() {
    let rank_matrix = mat(vec![vec![1, 2, 3, 4], vec![2, 4, 6, 8], vec![1, 1, 1, 1]]);
    let rank = solve(&rank_matrix, &Opts::new().with_method(MethodId::MatrixRank)).unwrap();
    assert!(verify(&rank).passed());

    let inverse_matrix = mat(vec![vec![2, 1, 0], vec![1, 2, 1], vec![0, 1, 2]]);
    let inverse = solve(
        &inverse_matrix,
        &Opts::new().with_method(MethodId::MatrixInverse),
    )
    .unwrap();
    assert!(verify(&inverse).passed());

    for solution in [&rank, &inverse] {
        let row_ops: Vec<&Expr> = solution
            .steps
            .iter()
            .filter(|step| step.rule.as_str() == "matrix_row_op")
            .map(|step| step.args.first().unwrap())
            .collect();
        assert!(!row_ops.is_empty(), "expected row operations");
        assert!(
            row_ops.windows(2).all(|pair| pair[0] != pair[1]),
            "row operation descriptions would repeat: {row_ops:?}"
        );
    }
}

#[test]
fn trigonometric_determinant_verifies_and_forgeries_are_rejected() {
    let a = sym("a");
    let cos = Expr::func(FuncKind::Cos, vec![a.clone()]);
    let sin = Expr::func(FuncKind::Sin, vec![a.clone()]);
    let rot = Expr::matrix(vec![
        vec![cos.clone(), Expr::mul(vec![i(-1), sin.clone()])],
        vec![sin, cos],
    ]);
    let det_rot = Expr::det(rot);
    let solution = solve(&det_rot, &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "verification failed");

    // Verifier accepts real-domain trig equivalence `det(rot) = 1`.
    let real = Domain::real();
    let one_ans = expression_answer(i(1));
    let real_ctx = VerificationContext::new(&det_rot, None, &[], &real, Some(&one_ans));
    let real_step = step(
        "real-det",
        det_rot.clone(),
        i(1),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    assert!(
        verify_step(&real_ctx, &real_step, 0).failure.is_none(),
        "real-domain trig determinant must certify 1"
    );

    // Forged false determinant value on real domain must fail.
    let wrong = expression_answer(i(2));
    let ctx = VerificationContext::new(&det_rot, None, &[], &real, Some(&wrong));
    let forged_step = step(
        "forged-det",
        det_rot.clone(),
        i(2),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    assert!(verify_step(&ctx, &forged_step, 0).failure.is_some());

    // Real-only trig_equiv fallback must NOT certify on Complex base set.
    let mut complex = Domain::real();
    complex.base_set = BaseSet::Complex;
    let c_ctx = VerificationContext::new(&det_rot, None, &[], &complex, Some(&one_ans));
    let c_step = step(
        "complex-det",
        det_rot.clone(),
        i(1),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    assert!(verify_step(&c_ctx, &c_step, 0).failure.is_some());
}

#[test]
fn unguarded_trig_pole_determinants_are_rejected() {
    let a = sym("a");
    let real = Domain::real();
    let one_ans = expression_answer(i(1));

    // Forged unguarded trig-pole answer (`tan(a) * cot(a)`) on identity det must be rejected.
    let id = Expr::det(mat(vec![vec![1, 0], vec![0, 1]]));
    let mut base_sol = solve(&id, &Opts::new()).unwrap();
    assert!(verify(&base_sol).passed());
    let tan_cot = Expr::mul(vec![
        Expr::func(FuncKind::Tan, vec![a.clone()]),
        Expr::func(FuncKind::Cot, vec![a.clone()]),
    ]);
    base_sol.answer = Answer::Expr(tan_cot);
    assert!(
        !verify(&base_sol).passed(),
        "unguarded trig-pole answer must be rejected"
    );

    // Forged unguarded trig-pole determinant via ctx.original_problem fallback must be rejected.
    let trig_pole_det = Expr::det(Expr::matrix(vec![
        vec![Expr::func(FuncKind::Tan, vec![a.clone()]), i(0)],
        vec![i(0), Expr::func(FuncKind::Cot, vec![a])],
    ]));
    let p_ctx = VerificationContext::new(&trig_pole_det, None, &[], &real, Some(&one_ans));
    let p_step = step(
        "forged-trig-pole-det",
        i(1),
        i(1),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Determinant,
        },
    );
    assert!(
        verify_step(&p_ctx, &p_step, 0).failure.is_some(),
        "unguarded trig-pole determinant must be rejected"
    );
}

#[test]
fn linearize_trig_products_dos_towers_stay_bounded() {
    let real = Domain::real();
    let one_ans = expression_answer(i(1));
    let a2 = Expr::add(vec![i(1), i(1)]);
    let a4 = Expr::add(vec![i(1); 4]);
    let a8 = Expr::add(vec![i(1); 8]);
    let mut tower = Expr::mul(vec![
        a8.clone(),
        a8.clone(),
        Expr::func(FuncKind::Sin, vec![sym("x")]),
    ]);
    for _ in 0..5 {
        let q = Expr::mul(vec![a2.clone(), tower]);
        tower = Expr::mul(vec![a8.clone(), a4.clone(), Expr::add(vec![q, i(1)])]);
    }
    let mut trig_pow = Expr::func(FuncKind::Sin, vec![sym("x")]);
    for _ in 0..20 {
        trig_pow = Expr::pow(Expr::func(FuncKind::Sin, vec![trig_pow]), i(4));
    }
    let factored_u = Expr::mul(vec![
        Expr::pow(Expr::add(vec![sym("x1"), i(1)]), i(15)),
        Expr::pow(Expr::add(vec![sym("x2"), i(1)]), i(15)),
        Expr::pow(Expr::add(vec![sym("x3"), i(1)]), i(15)),
    ]);
    let factored_sum = Expr::add(vec![
        Expr::pow(
            Expr::func(FuncKind::Sin, vec![factored_u]),
            i(4)
        );
        31
    ]);
    for (label, expr) in [
        ("tower", tower),
        ("trig_pow", trig_pow),
        ("factored_sum", factored_sum),
    ] {
        let det_expr = Expr::det(Expr::matrix(vec![vec![expr]]));
        let d_ctx = VerificationContext::new(&det_expr, None, &[], &real, Some(&one_ans));
        let d_step = step(
            "dos-det",
            det_expr.clone(),
            i(1),
            Obligation::MatrixCheck {
                kind: MatrixCheckKind::Determinant,
            },
        );
        let start = std::time::Instant::now();
        assert!(verify_step(&d_ctx, &d_step, 0).failure.is_some());
        assert!(
            start.elapsed().as_secs() < 2,
            "{label} took {:?}",
            start.elapsed()
        );
    }
}

#[test]
fn three_by_three_trig_determinants_simplify_to_zero_with_multistep_trace() {
    for input in [
        "{det({mat({mat_row({(sin({α}))^2},{cos({2α})},{(cos({α}))^2})},{mat_row({(sin({β}))^2},{cos({2β})},{(cos({β}))^2})},{mat_row({(sin({γ}))^2},{cos({2γ})},{(cos({γ}))^2})})})}",
        "{det({mat({mat_row({(sin({α}))^2},{1},{(cos({α}))^2})},{mat_row({(sin({β}))^2},{1},{(cos({β}))^2})},{mat_row({(sin({γ}))^2},{1},{(cos({γ}))^2})})})}",
    ] {
        let problem = math_core::to_expr(&math_core::parse_protocol(input).unwrap()).unwrap();
        let sol = solve(&problem, &Opts::new()).unwrap();
        assert!(verify(&sol).passed(), "verify failed for {input}");
        assert_eq!(sol.answer, Answer::Expr(i(0)), "expected 0 for {input}");
        assert!(
            sol.steps.len() >= 2,
            "expected >=2 steps for {input}, got {}",
            sol.steps.len()
        );
        assert_eq!(sol.steps[0].rule.as_str(), "matrix_det_expand");
    }
}

fn solve_rank(rows: Vec<Vec<Expr>>) -> math_core::ast::Solution {
    let solution = solve(
        &Expr::matrix(rows),
        &Opts::new().with_method(MethodId::MatrixRank),
    )
    .unwrap();
    assert!(verify(&solution).passed());
    solution
}

#[test]
fn rank_is_uniform_even_if_no_single_maximal_minor_is_everywhere_nonzero() {
    let t = sym("t");
    let adjacent = Expr::add(vec![t.clone(), i(-1)]);
    for rows in [
        vec![vec![t.clone(), adjacent.clone()], vec![i(0), i(0)]],
        vec![vec![t.clone(), i(0)], vec![adjacent.clone(), i(0)]],
    ] {
        let q = solve_rank(rows);
        assert!(q.domain.constraints.is_empty());
        assert_eq!(q.answer, Answer::Expr(i(1)));
    }
}

#[test]
fn only_common_zeros_of_the_maximal_minors_change_the_rank() {
    let t = sym("t");
    let adjacent = Expr::add(vec![t.clone(), i(-1)]);
    let factor = Expr::add(vec![t.clone(), i(-2)]);
    let mut q = solve_rank(vec![
        vec![t, i(0)],
        vec![adjacent, i(0)],
        vec![i(0), factor],
    ]);
    let Answer::Conditional { branches } = &mut q.answer else {
        panic!("missing exceptional fiber")
    };
    assert_eq!(branches.len(), 2);
    for branch in branches.iter() {
        assert_eq!(branch.condition.guards().len(), 1);
        let guard = branch.condition.guards().first().unwrap();
        let expected = match guard.op() {
            math_core::ast::RelOp::Eq => 1,
            math_core::ast::RelOp::Neq => 2,
            _ => panic!("expected a zero test"),
        };
        assert_eq!(*branch.answer, Answer::Expr(i(expected)));
    }
    branches.pop();
    assert!(!verify(&q).passed());
}
#[test]
fn a_variable_pivot_does_not_require_a_guard_for_constant_rank() {
    let a = sym("a");
    let q = solve_rank(vec![
        vec![a.clone(), Expr::add(vec![a, i(-1)])],
        vec![i(1), i(1)],
    ]);
    assert!(q.domain.constraints.is_empty());
    assert_eq!(q.answer, Answer::Expr(i(2)));
}

#[test]
fn hiding_a_shared_zero_behind_different_minors_does_not_prove_a_uniform_rank() {
    let a = sym("a");
    let plain = vec![
        vec![a.clone(), i(0)],
        vec![Expr::add(vec![a.clone(), i(-1)]), i(0)],
    ];
    let mut q = solve_rank(plain);
    assert_eq!(q.answer, Answer::Expr(i(1)));
    let wrong = Expr::matrix(vec![vec![a.clone(), i(0)], vec![Expr::pow(a, i(2)), i(0)]]);
    q.problem = wrong.clone();
    q.steps[0].before = wrong.clone();
    q.steps[0].args = vec![wrong];
    assert!(!verify(&q).passed());
}

#[test]
fn coprime_multivariate_minors_can_still_vanish_together() {
    let mut q = solve_rank(vec![vec![sym("a"), i(0)], vec![i(1), i(0)]]);
    assert_eq!(q.answer, Answer::Expr(i(1)));
    let wrong = Expr::matrix(vec![vec![sym("a"), i(0)], vec![sym("b"), i(0)]]);
    q.problem = wrong.clone();
    q.steps[0].before = wrong.clone();
    q.steps[0].args = vec![wrong];
    assert!(!verify(&q).passed());
}

#[path = "matrix_det_rank/algebraic.rs"]
mod algebraic;
