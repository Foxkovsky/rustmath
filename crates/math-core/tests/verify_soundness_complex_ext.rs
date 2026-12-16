//! Companion negative TCB soundness tests for Epic 5 complex verification.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, BaseSet, Completeness, Constraint, Domain, Expr, MatrixCheckKind, MatrixStepKind,
    Obligation, RelOp, Step, StepKind, SymbolId,
};
use math_core::verify::fixtures::{expression_answer, root, root_set, step};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{parse_protocol, to_expr_for_solve};

fn parse_expr(input: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap()
}

fn complex_domain() -> Domain {
    let mut dom = Domain::real();
    dom.base_set = BaseSet::Complex;
    dom
}

fn conclusion_step(expr: &Expr, rule: &str, obligation: Obligation) -> Step {
    let mut s = step(rule, expr.clone(), expr.clone(), obligation);
    s.kind = StepKind::Conclusion;
    s
}

#[test]
fn rejects_forged_complex_poly_roots_and_duplicate_rect_polar() {
    let problem = parse_expr(r"{z^4-(1+\i) z^2+2(1+\i)=0}");
    let var = SymbolId::new("z");
    let dom = complex_domain();

    // Forged duplicate: 1+i listed both in rectangular form AND polar form sqrt(2)*(cos(pi/4)+i*sin(pi/4)).
    let dup_answer = root_set(vec![
        root(parse_expr(r"{1+\i}"), 1),
        root(
            parse_expr(r"{root2({2})*(cos({frac({\pi},{4})})+\i*sin({frac({\pi},{4})}))}"),
            1,
        ),
        root(parse_expr(r"{-1-\i}"), 1),
        root(
            parse_expr(r"{root({4},{2})*(cos({frac({7\pi},{8})})+\i*sin({frac({7\pi},{8})}))}"),
            1,
        ),
    ]);
    let st = conclusion_step(
        &problem,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 4 },
    );
    let ctx = VerificationContext::new(&problem, Some(&var), &[], &dom, Some(&dup_answer));
    assert!(verify_step(&ctx, &st, 0).failure.is_some());

    // Forged wrong root on quadratic.
    let quad = parse_expr(r"{z^2+(5-2\i) z+5(1-\i)=0}");
    let wrong_answer = root_set(vec![
        root(parse_expr(r"{-2+\i}"), 1),
        root(parse_expr(r"{-3-\i}"), 1),
    ]);
    let qstep = conclusion_step(
        &quad,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 2 },
    );
    let qctx = VerificationContext::new(&quad, Some(&var), &[], &dom, Some(&wrong_answer));
    assert!(verify_step(&qctx, &qstep, 0).failure.is_some());

    // Rejects complex root isolation claimed under BaseSet::Real.
    let real_dom = Domain::real();
    let ok_answer = root_set(vec![
        root(parse_expr(r"{-2+\i}"), 1),
        root(parse_expr(r"{-3+\i}"), 1),
    ]);
    let rctx = VerificationContext::new(&quad, Some(&var), &[], &real_dom, Some(&ok_answer));
    assert!(verify_step(&rctx, &qstep, 0).failure.is_some());
}

#[test]
fn rejects_forged_modulus_root_and_false_no_solution() {
    let var = SymbolId::new("z");
    let dom = complex_domain();

    // Wrong root for solvable |z| - z = 1 + 2i.
    let solvable = parse_expr(r"{abs({z})-z=1+2\i}");
    let bad_root = root_set(vec![root(parse_expr(r"{1-2\i}"), 1)]);
    let st = conclusion_step(
        &solvable,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 1 },
    );
    let ctx = VerificationContext::new(&solvable, Some(&var), &[], &dom, Some(&bad_root));
    assert!(verify_step(&ctx, &st, 0).failure.is_some());

    // False NoSolution on solvable |z| - z = 1 + 2i.
    let false_nosol = Answer::NoSolution {
        base_set: BaseSet::Complex,
    };
    let ns_step = conclusion_step(&solvable, "complex_poly_roots", Obligation::NoSolutionProof);
    let ns_ctx = VerificationContext::new(&solvable, Some(&var), &[], &dom, Some(&false_nosol));
    assert!(verify_step(&ns_ctx, &ns_step, 0).failure.is_some());

    // Forged candidate root on infeasible |z| - z = -1 + 2i.
    let infeasible = parse_expr(r"{abs({z})-z=-1+2\i}");
    let fake_cand = root_set(vec![root(parse_expr(r"{-frac({3},{2})-2\i}"), 1)]);
    let inf_step = conclusion_step(
        &infeasible,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 1 },
    );
    let inf_ctx = VerificationContext::new(&infeasible, Some(&var), &[], &dom, Some(&fake_cand));
    assert!(verify_step(&inf_ctx, &inf_step, 0).failure.is_some());
}

#[test]
fn rejects_forged_complex_linear_system_and_two_unknown_single_eq() {
    let dom = complex_domain();
    let sys = parse_expr(
        r"{system({=({(3-\i) z_1+(4+2\i) z_2},{1+3\i})},{=({(4+2\i) z_1-(2+3\i) z_2},{7})})}",
    );
    let vars = vec![SymbolId::new("z_1"), SymbolId::new("z_2")];

    let mut wrong_map = BTreeMap::new();
    wrong_map.insert(SymbolId::new("z_1"), Expr::int(1));
    wrong_map.insert(SymbolId::new("z_2"), parse_expr(r"{-\i}"));
    let wrong_sol = Answer::SystemSolution {
        assignments: wrong_map,
        free_vars: Vec::new(),
        completeness: Completeness::Complete,
    };
    let sub_step = conclusion_step(&sys, "system_substitution", Obligation::SystemSubstitution);
    let ctx = VerificationContext::new(&sys, None, &vars, &dom, Some(&wrong_sol));
    assert!(verify_step(&ctx, &sub_step, 0).failure.is_some());

    // False NoSolution on a solvable complex linear system.
    let false_nosol = Answer::NoSolution {
        base_set: BaseSet::Complex,
    };
    let ns_step = conclusion_step(&sys, "system_no_solution", Obligation::NoSolutionProof);
    let ns_ctx = VerificationContext::new(&sys, None, &vars, &dom, Some(&false_nosol));
    assert!(verify_step(&ns_ctx, &ns_step, 0).failure.is_some());

    // Rejects underdetermined 1-equation 2-unknown system claiming a unique Complex solution.
    let under = parse_expr(r"{system({=({(1+\i) x+(-2+5\i) y},{-4+17\i})})}");
    let xy = vec![SymbolId::new("x"), SymbolId::new("y")];
    let mut xy_map = BTreeMap::new();
    xy_map.insert(SymbolId::new("x"), Expr::int(2));
    xy_map.insert(SymbolId::new("y"), Expr::int(3));
    let forged_unique = Answer::SystemSolution {
        assignments: xy_map,
        free_vars: Vec::new(),
        completeness: Completeness::Complete,
    };
    let u_step = conclusion_step(
        &under,
        "system_substitution",
        Obligation::SystemSubstitution,
    );
    let u_ctx = VerificationContext::new(&under, None, &xy, &dom, Some(&forged_unique));
    assert!(verify_step(&u_ctx, &u_step, 0).failure.is_some());
}

#[test]
fn rejects_trig_identity_leakage_into_complex_matrix_inverse() {
    let prob = parse_expr(
        r"{(mat({mat_row({cos({α})},{-sin({α})})},{mat_row({sin({α})},{cos({α})})}))^(-1)}",
    );
    let claimed =
        parse_expr(r"{mat({mat_row({cos({α})},{sin({α})})},{mat_row({-sin({α})},{cos({α})})})}");
    let st = step(
        "matrix_inverse_eval",
        prob.clone(),
        claimed.clone(),
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Inverse,
        },
    );
    let answer = expression_answer(claimed);
    // Real-only trig identity cos^2(α)+sin^2(α)=1 MUST NOT leak into BaseSet::Complex!
    let dom = complex_domain();
    let ctx = VerificationContext::new(&prob, None, &[], &dom, Some(&answer));
    assert!(verify_step(&ctx, &st, 0).failure.is_some());

    // C6: AugmentIdentity must also reject Real trig identities under BaseSet::Complex.
    let before = parse_expr(r"{mat({mat_row({(cos({α}))^2+(sin({α}))^2})})}");
    let after = parse_expr(r"{mat({mat_row({1},{1})})}");
    let aug = step(
        "matrix_inverse_augment",
        before.clone(),
        after,
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentIdentity,
        },
    );
    let aug_ctx = VerificationContext::new(&before, None, &[], &dom, None);
    assert!(verify_step(&aug_ctx, &aug, 0).failure.is_some());
}

#[test]
fn rejects_zero_poly_and_odd_pi12_dup() {
    let var = SymbolId::new("z");
    let dom = complex_domain();

    // C1: Zero polynomial `z - z = 0` must NEVER accept forged RootSet.
    let zero_poly = parse_expr(r"{z-z=0}");
    let forged = root_set(vec![root(Expr::int(42), 1)]);
    let st1 = conclusion_step(
        &zero_poly,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 1 },
    );
    let ctx1 = VerificationContext::new(&zero_poly, Some(&var), &[], &dom, Some(&forged));
    assert!(verify_step(&ctx1, &st1, 0).failure.is_some());

    // C2: Odd pi/12 mixed rect + polar duplicate on z^3 - 2 - 2i = 0 must be rejected.
    let cubic = parse_expr(r"{z^3-2-2\i=0}");
    let dup_odd = root_set(vec![
        root(
            parse_expr(r"{frac({1+root2({3})},{2})+\i*frac({root2({3})-1},{2})}"),
            1,
        ),
        root(
            parse_expr(r"{root2({2})*(cos({frac({\pi},{12})})+\i*sin({frac({\pi},{12})}))}"),
            1,
        ),
        root(parse_expr(r"{-1+\i}"), 1),
    ]);
    let st2 = conclusion_step(
        &cubic,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 3 },
    );
    let ctx2 = VerificationContext::new(&cubic, Some(&var), &[], &dom, Some(&dup_odd));
    assert!(verify_step(&ctx2, &st2, 0).failure.is_some());
}

#[test]
fn rejects_overflow_forgeries_and_domain_bypass() {
    let var = SymbolId::new("z");
    let dom = complex_domain();

    // C3: Derivative overflow on 2^65535 * z^2 - 2^65535 = 0 must not forge multiplicity 2.
    let big = Expr::pow(Expr::int(2), Expr::int(65535));
    let big_poly = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::mul(vec![big.clone(), Expr::pow(Expr::sym("z"), Expr::int(2))]),
            Expr::mul(vec![Expr::int(-1), big]),
        ]),
        Expr::int(0),
    );
    let forged_mult = root_set(vec![root(Expr::int(1), 2)]);
    let st3 = conclusion_step(
        &big_poly,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 2 },
    );
    let ctx3 = VerificationContext::new(&big_poly, Some(&var), &[], &dom, Some(&forged_mult));
    assert!(verify_step(&ctx3, &st3, 0).failure.is_some());

    // C4: Bit-budget overflow in modulus_satisfies must not forge NoSolution on solvable eq.
    let big_mod = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::func(math_core::ast::FuncKind::Abs, vec![Expr::sym("z")]),
            Expr::sym("z"),
        ]),
        Expr::add(vec![
            Expr::pow(Expr::int(2), Expr::int(17000)),
            Expr::Const(math_core::ast::MathConst::I),
        ]),
    );
    let ns_ans = Answer::NoSolution {
        base_set: BaseSet::Complex,
    };
    let st4 = conclusion_step(&big_mod, "complex_poly_roots", Obligation::NoSolutionProof);
    let ctx4 = VerificationContext::new(&big_mod, Some(&var), &[], &dom, Some(&ns_ans));
    assert!(verify_step(&ctx4, &st4, 0).failure.is_some());

    // C5: Excluded root under Constraint::NonZero(z - 1) must be rejected.
    let pow0_eq = parse_expr(r"{(z-1)^0+z-2=0}");
    let mut guarded_dom = complex_domain();
    guarded_dom.insert(Constraint::non_zero(parse_expr(r"{z-1}")));
    let bad_z1 = root_set(vec![root(Expr::int(1), 1)]);
    let st5 = conclusion_step(
        &pow0_eq,
        "complex_poly_roots",
        Obligation::RootIsolation { degree: 1 },
    );
    let ctx5 = VerificationContext::new(&pow0_eq, Some(&var), &[], &guarded_dom, Some(&bad_z1));
    assert!(verify_step(&ctx5, &st5, 0).failure.is_some());

    // Forged intermediate Transform step on a valid De Moivre RootSet must be rejected.
    let dm_prob = parse_expr(r"{root({2},{1})}");
    let valid_dm = root_set(vec![root(Expr::int(1), 1), root(Expr::int(-1), 1)]);
    let forged_dm = Step::transform(
        math_core::ast::RuleId::new("complex_arith_eval"),
        dm_prob.clone(),
        Expr::int(999_999),
        Obligation::ComplexIdentity { check_polar: false },
        math_core::ast::Confidence::Proved,
        Vec::new(),
    );
    let ctx_dm = VerificationContext::new(&dm_prob, None, &[], &dom, Some(&valid_dm));
    assert!(verify_step(&ctx_dm, &forged_dm, 0).failure.is_some());
}
