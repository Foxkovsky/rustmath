//! Soundness and regression tests for M2 equations and verifiers.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Domain, Expr, InjectiveKind, MathConst, Obligation, RelOp, RootVerdict,
    RuleId, Step, StepDetail,
};
use math_core::verify::{VerificationContext, verify_step};
use math_core::{Opts, parse_protocol, solve_with_report, to_expr_for_solve};

fn solve_proto(input: &str) -> (math_core::ast::Solution, math_core::ast::Report) {
    let node = parse_protocol(input).expect("parse protocol");
    let expr = to_expr_for_solve(&node).expect("convert");
    solve_with_report(&expr, &Opts::new()).expect("solve")
}

#[test]
fn exp_take_log_rejects_negative_and_zero_coefficients() {
    let x = Expr::sym("x");
    let e_pow_x = Expr::pow(Expr::constant(MathConst::E), x.clone());
    let neg_problem = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![Expr::int(-5), e_pow_x.clone()]),
        Expr::int(8),
    );
    let neg_step = Step::transform(
        RuleId::new("test_exp_neg"),
        neg_problem.clone(),
        Expr::rel(
            RelOp::Eq,
            x.clone(),
            Expr::ln(Expr::mul(vec![
                Expr::int(8),
                Expr::pow(Expr::int(-5), Expr::int(-1)),
            ])),
        ),
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpTakeLog,
        },
        Confidence::Proved,
        Vec::new(),
    );
    let domain = Domain::real();
    let ctx = VerificationContext::new(&neg_problem, None, &[], &domain, None);
    assert!(!verify_step(&ctx, &neg_step, 0).passed());

    let zero_problem = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![Expr::int(0), e_pow_x]),
        Expr::int(8),
    );
    let zero_step = Step::transform(
        RuleId::new("test_exp_zero"),
        zero_problem.clone(),
        Expr::rel(RelOp::Eq, x, Expr::int(0)),
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpTakeLog,
        },
        Confidence::Proved,
        Vec::new(),
    );
    let zctx = VerificationContext::new(&zero_problem, None, &[], &domain, None);
    assert!(!verify_step(&zctx, &zero_step, 0).passed());
}

#[test]
fn exp_same_base_handles_negative_fractional_rational_log() {
    let x = Expr::sym("x");
    let before = Expr::rel(
        RelOp::Eq,
        Expr::pow(Expr::int(4), x.clone()),
        Expr::rat(1, 8),
    );
    let wrong_after = Expr::rel(RelOp::Eq, x.clone(), Expr::rat(3, 2));
    let right_after = Expr::rel(RelOp::Eq, x, Expr::rat(-3, 2));
    let domain = Domain::real();
    let ctx = VerificationContext::new(&before, None, &[], &domain, None);

    let wrong = Step::transform(
        RuleId::new("test_wrong_log"),
        before.clone(),
        wrong_after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpSameBase,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(!verify_step(&ctx, &wrong, 0).passed());

    let right = Step::transform(
        RuleId::new("test_right_log"),
        before.clone(),
        right_after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::ExpSameBase,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(verify_step(&ctx, &right, 0).passed());
}

#[test]
fn abs_negative_rhs_concludes_directly_without_split() {
    for input in ["{abs({5*x+9})=-3}", "{-3=abs({5*x+9})}"] {
        let (solution, report) = solve_proto(input);
        assert!(report.passed());
        assert!(matches!(solution.answer, Answer::NoSolution { .. }));
        assert_eq!(solution.steps.len(), 1);
        assert!(solution.steps[0].detail.is_none());
    }
}

#[test]
fn two_radical_difference_with_negative_rhs_solves() {
    let (solution, report) = solve_proto("{root2({x})-root2({x+5})=-1}");
    assert!(report.passed());
    let Answer::RootSet { roots, .. } = solution.answer else {
        panic!("expected root set");
    };
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].expr, Expr::int(4));
}

#[test]
fn two_radical_sum_rejects_extraneous_difference_root() {
    let (solution, report) = solve_proto("{root2({x})+root2({x+5})=1}");
    assert!(report.passed());
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
}

#[test]
fn radical_root_checks_populate_side_evaluations() {
    let (solution, report) = solve_proto("{root2({x+1})=x-1}");
    assert!(report.passed());
    let checks = solution
        .steps
        .iter()
        .find_map(|step| match step.detail.as_ref() {
            Some(StepDetail::RootChecks(items)) => Some(items),
            _ => None,
        })
        .expect("root checks detail");
    let extraneous = checks
        .iter()
        .find(|item| item.verdict == RootVerdict::ExtraneousMismatch)
        .expect("extraneous check");
    assert!(extraneous.lhs_eval.is_some());
    assert!(extraneous.rhs_eval.is_some());
}

#[test]
fn log_substitution_cannot_discard_zero_from_a_polynomial() {
    // x² = 4 x⁴ also has x=0, which no signed exponential can produce.
    let before = Expr::rel(
        RelOp::Eq,
        Expr::pow(Expr::sym("x"), Expr::int(2)),
        Expr::mul(vec![
            Expr::pow(Expr::sym("x"), Expr::int(4)),
            Expr::pow(Expr::int(2), Expr::log(Expr::int(4), Expr::int(2))),
        ]),
    );
    let after = Expr::rel(
        RelOp::Eq,
        Expr::pow(Expr::sym("x"), Expr::int(2)),
        Expr::rat(1, 4),
    );
    let domain = Domain::real();
    let ctx = VerificationContext::new(&before, None, &[], &domain, None);
    let step = Step::transform(
        RuleId::new("test_drop_zero"),
        before.clone(),
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::LogSameBase,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(!verify_step(&ctx, &step, 0).passed());
}

#[test]
fn injective_transforms_must_start_from_an_equation() {
    let before = Expr::sym("x");
    let domain = Domain::real();
    let ctx = VerificationContext::new(&before, None, &[], &domain, None);
    for kind in [
        InjectiveKind::ExpSameBase,
        InjectiveKind::ExpTakeLog,
        InjectiveKind::LogSameBase,
        InjectiveKind::LogLift,
        InjectiveKind::OddRoot,
    ] {
        let step = Step::transform(
            RuleId::new("test_missing_relation"),
            before.clone(),
            Expr::int(42),
            Obligation::ApplyInjective { kind },
            Confidence::Proved,
            Vec::new(),
        );
        assert!(!verify_step(&ctx, &step, 0).passed(), "{kind:?}");
    }
}

#[test]
fn log_substitution_must_conclude_with_an_equation() {
    let before = Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(2));
    let domain = Domain::real();
    let ctx = VerificationContext::new(&before, None, &[], &domain, None);
    let step = Step::transform(
        RuleId::new("test_missing_result_relation"),
        before.clone(),
        Expr::int(42),
        Obligation::ApplyInjective {
            kind: InjectiveKind::LogSameBase,
        },
        Confidence::Proved,
        Vec::new(),
    );
    assert!(!verify_step(&ctx, &step, 0).passed());
}

#[test]
fn log_fallback_does_not_certify_an_unrelated_equation() {
    for input in ["{x=2}", "{x+log({2},{2})=3}", "{x^2=2^log({x^2},{4})}"] {
        let sol = solve_proto(input).0;
        let ctx = VerificationContext::new(&sol.problem, None, &[], &sol.domain, None);
        let step = Step::transform(
            RuleId::new("test_wrong_log_fallback"),
            sol.problem.clone(),
            Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(1)),
            Obligation::ApplyInjective {
                kind: InjectiveKind::LogSameBase,
            },
            Confidence::Proved,
            Vec::new(),
        );
        assert!(!verify_step(&ctx, &step, 0).passed(), "{input}");
    }
}
