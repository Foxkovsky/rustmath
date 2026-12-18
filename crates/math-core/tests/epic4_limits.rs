//! Epic 4 regression tests: rational cancellation, parametric limits, nested radicals,
//! shifted trig limits, exponential ratio sequences, bounded-oscillation squeeze,
//! and adversarial TCB soundness rejection tests.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, LimitDir, LimitStepKind, Obligation, Opts, RuleId,
    Step, SymbolId,
};
use math_core::verify::{VerificationContext, verify, verify_step};
use math_core::{parse_protocol, solve, to_expr_for_solve};

fn parse_expr(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse {proto}: {e}"));
    to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr {proto}: {e:?}"))
}

fn assert_limit_proved(proto: &str, min_steps: usize) -> math_core::ast::Solution {
    let expr = parse_expr(proto);
    let sol = solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("solve {proto}: {e:?}"));
    let report = verify(&sol);
    assert!(
        report.passed(),
        "verify failed for {proto}: {report:?}\nanswer={:?}",
        sol.answer
    );
    for sr in &report.step_reports {
        assert_eq!(
            sr.confidence,
            Some(Confidence::Proved),
            "expected Proved step for {proto}, got {sr:?}"
        );
    }
    assert!(
        sol.steps.len() >= min_steps,
        "expected >= {min_steps} steps for {proto}, got {}",
        sol.steps.len()
    );
    sol
}

fn assert_limit_rejected(problem: Expr, claimed: Expr, domain: &Domain, label: &str) {
    let answer = Answer::Expr(claimed.clone());
    let step = Step::conclusion(
        RuleId::new("limit_direct"),
        problem.clone(),
        claimed,
        Obligation::LimitCheck,
        Confidence::Proved,
        Vec::new(),
    );
    let ctx = VerificationContext::new(&problem, None, &[], domain, Some(&answer));
    let report = verify_step(&ctx, &step, 0);
    assert!(
        !report.passed(),
        "expected TCB rejection for forged {label}, got {report:?}"
    );
}

#[test]
fn epic4_rational_cancellation_at_infinity() {
    let cases = [
        (
            "{lim({n},{\\infty},{frac({(n+2)^3-(n-2)^3},{95n^3+39n})})}",
            Expr::int(0),
        ),
        (
            "{lim({n},{\\infty},{frac({(n+3)^4-(n-3)^4},{95n^3+39n})})}",
            Expr::rat(24, 95),
        ),
        (
            "{lim({x},{\\infty},{frac({x^3},{2x^2-1})-frac({x^2},{2x+1})})}",
            Expr::rat(1, 4),
        ),
        (
            "{lim({n},{\\infty},{frac({2n-1},{5n+7})-frac({1+2n^3},{2+5n^3})})}",
            Expr::int(0),
        ),
    ];
    for (proto, expected) in cases {
        let sol = assert_limit_proved(proto, 3);
        assert_eq!(sol.answer, Answer::Expr(expected), "mismatch for {proto}");
    }
}

#[test]
fn epic4_parametric_limits_and_guards() {
    let cases = [
        ("{lim({h},{0},{frac({(x+h)^3-x^3},{h})})}", 2, 0),
        ("{lim({x},{a},{frac({x^2-(a+1)x+a},{x^3-a^3})})}", 2, 1),
        ("{lim({x},{1},{frac({x^m-1},{x^n-1})})}", 2, 1),
        ("{lim({x},{0},{frac({\\e^(a x)-\\e^(b x)},{x})})}", 2, 0),
        ("{lim({x},{0},{frac({cos({α x})-cos({β x})},{x^2})})}", 3, 0),
        ("{lim({x},{1},{frac({a^x-a},{x-1})})}", 2, 1),
    ];
    for (proto, min_steps, min_guards) in cases {
        let sol = assert_limit_proved(proto, min_steps);
        assert!(
            sol.domain.constraints.len() >= min_guards,
            "expected >= {min_guards} domain guards for {proto}, got {:?}",
            sol.domain.constraints
        );
    }
}

#[test]
fn epic4_nested_radicals_and_conjugates() {
    let s1 = assert_limit_proved(
        "{lim({x},{+\\infty},{root2({x+root2({x+root2({x})})})-root2({x})})}",
        2,
    );
    assert_eq!(s1.answer, Answer::Expr(Expr::rat(1, 2)));
    let s2 = assert_limit_proved(
        "{lim({x},{0},{frac({root2({2+x})-root2({2-x})},{root({3},{2+x})-root({3},{2-x})})})}",
        2,
    );
    assert!(matches!(s2.answer, Answer::Expr(_)));
    let s3 = assert_limit_proved(
        "{lim({x},{\\infty},{x^(frac({3},{2}))*(root2({x^3+2})-root2({x^3-2}))})}",
        2,
    );
    assert_eq!(s3.answer, Answer::Expr(Expr::int(2)));
    let s4 = assert_limit_proved(
        "{lim({x},{+\\infty},{frac({root2({2x})},{root2({3x+root2({3x+root2({3x})})})})})}",
        2,
    );
    assert!(matches!(s4.answer, Answer::Expr(_)));
    let s5 = assert_limit_proved("{lim({n},{\\infty},{root2({n+2})-root2({n})})}", 2);
    assert_eq!(s5.answer, Answer::Expr(Expr::int(0)));
}

#[test]
fn epic4_shifted_trig_exp_ratio_and_squeeze() {
    let s1 = assert_limit_proved(
        "{lim({x},{frac({\\pi},{4})},{frac({root2({2})-2 cos({x})},{\\pi-4x})})}",
        2,
    );
    assert!(matches!(s1.answer, Answer::Expr(_)));
    let s2 = assert_limit_proved("{lim({x},{\\pi},{frac({sin({7x})},{tan({3x})})})}", 2);
    assert_eq!(s2.answer, Answer::Expr(Expr::rat(-7, 3)));
    let s3 = assert_limit_proved(
        "{lim({x},{frac({\\pi},{2})},{(frac({\\pi},{2})-x)*tan({x})})}",
        3,
    );
    assert_eq!(s3.answer, Answer::Expr(Expr::int(1)));
    let s4 = assert_limit_proved("{lim({n},{\\infty},{frac({2^n+3^n},{2^n-3^n})})}", 2);
    assert_eq!(s4.answer, Answer::Expr(Expr::int(-1)));
    let s5 = assert_limit_proved(
        "{lim({n},{\\infty},{frac({root({3},{n^2}) sin({n^2})},{n-1})})}",
        2,
    );
    assert_eq!(s5.answer, Answer::Expr(Expr::int(0)));
    // Squeeze without Root(...) must not fail with NoOpTransform:
    let s6 = assert_limit_proved("{lim({n},{\\infty},{frac({sin({n^2})},{n-1})})}", 1);
    assert_eq!(s6.answer, Answer::Expr(Expr::int(0)));
    // Divergent parametric ratio (a*x^2)/(b*x^3) must never return finite 0:
    let div = parse_expr("{lim({x},{0},{frac({a*x^2},{b*x^3})})}");
    if let Ok(sol) = solve(&div, &Opts::new()) {
        assert_ne!(sol.answer, Answer::Expr(Expr::int(0)));
    }
}

#[test]
fn epic4_tcb_rejects_unguarded_parametric_and_squeeze_forgeries() {
    let real = Domain::real();
    for (proto, claimed) in [
        (
            "{lim({x},{a},{frac({x^2-(a+1)x+a},{x^3-a^3})})}",
            "{frac({a-1},{3a^2})}",
        ),
        ("{lim({x},{1},{frac({x^m-1},{x^n-1})})}", "{frac({m},{n})}"),
        ("{lim({x},{1},{frac({a^x-a},{x-1})})}", "{a*ln({a})}"),
        ("{lim({n},{\\infty},{frac({n^2*sin({n^2})},{n-1})})}", "{0}"),
        (
            "{lim({n},{\\infty},{frac({root({3},{n^2})*tan({n^2})},{n-1})})}",
            "{0}",
        ),
        (
            "{lim({x},{+\\infty},{root2({x+root2({x+root2({x})})})-root2({x})})}",
            "{1}",
        ),
        ("{lim({n},{\\infty},{frac({2^n+3^n},{2^n-3^n})})}", "{1}"),
    ] {
        assert_limit_rejected(parse_expr(proto), parse_expr(claimed), &real, proto);
    }
    let mut complex_dom = Domain::real();
    complex_dom.base_set = BaseSet::Complex;
    assert_limit_rejected(
        parse_expr("{lim({n},{\\infty},{frac({root({3},{n^2}) sin({n^2})},{n-1})})}"),
        Expr::int(0),
        &complex_dom,
        "complex squeeze",
    );
}

#[test]
fn epic4_tcb_rejects_zero_times_undef_and_domain_boundary_forgeries() {
    let real = Domain::real();
    for (proto, claimed) in [
        ("{lim({x},{0},{frac({x^2*x^(-1)+x},{x})})}", "{1}"),
        ("{lim({x},{0},{frac({root2({x^2})},{x})})}", "{0}"),
        (
            "{lim({x},{0},{frac({(1+x^2)^(frac({1},{x}))-1},{x})})}",
            "{0}",
        ),
        ("{lim({x},{0},{frac({root({3},{x^2})},{x})})}", "{0}"),
        (
            "{lim({x},{a},{frac({sec({x})-sec({a})},{x-a})})}",
            "{sec({a})*tan({a})}",
        ),
        (
            "{lim({x},{0},{frac({x*tan({frac({\\pi},{4})+frac({\\pi},{4})})},{x})})}",
            "{tan({frac({\\pi},{4})+frac({\\pi},{4})})}",
        ),
        (
            "{lim({x},{0},{frac({x*root({2},{-1})},{x})})}",
            "{root({2},{-1})}",
        ),
        ("{lim({x},{0},{frac({x*asin({2})},{x})})}", "{asin({2})}"),
        ("{lim({x},{0},{frac({x*(-1)^\\pi},{x})})}", "{(-1)^\\pi}"),
        (
            "{lim({n},{\\infty},{frac({2^n+3^n},{2^n-3^n})})}",
            "{-frac({a},{a})}",
        ),
        (
            "{lim({n},{\\infty},{frac({root({3},{n^2}) sin({n^2})},{n-1})})}",
            "{frac({a-a},{a})}",
        ),
    ] {
        assert_limit_rejected(parse_expr(proto), parse_expr(claimed), &real, proto);
    }
    let x = SymbolId::new("x");
    let body = parse_expr("{frac({x^(frac({5},{2}))},{x})}");
    for dir in [LimitDir::Both, LimitDir::Left] {
        let prob = Expr::limit(body.clone(), Some(x.clone()), Expr::int(0), dir);
        assert_limit_rejected(prob, Expr::int(0), &real, "x^(5/2)/x out-of-domain");
    }
}

#[test]
fn epic4_tcb_rejects_forged_algebraic_and_lhopital_steps() {
    let real = Domain::real();
    let bad_before = parse_expr(
        "{lim({x},{+\\infty},{frac({root2({-x})},{root2({-x})})*(root2({x+1})-root2({x}))})}",
    );
    let bad_after = parse_expr("{lim({x},{+\\infty},{frac({1},{root2({x+1})+root2({x})})})}");
    let alg_step = Step::transform(
        RuleId::new("limit_conjugate"),
        bad_before.clone(),
        bad_after,
        Obligation::LimitStep {
            kind: LimitStepKind::Algebraic,
        },
        Confidence::Proved,
        Vec::new(),
    );
    let ctx = VerificationContext::new(&bad_before, None, &[], &real, None);
    assert!(!verify_step(&ctx, &alg_step, 0).passed());

    let lh_before = parse_expr("{lim({x},{0},{frac({x^2*x^(-2)},{x})})}");
    let lh_after = parse_expr("{lim({x},{0},{2*x*x^(-2)-2*x^2*x^(-3)})}");
    let lh_step = Step::transform(
        RuleId::new("limit_lhopital"),
        lh_before.clone(),
        lh_after,
        Obligation::LimitStep {
            kind: LimitStepKind::LHopital,
        },
        Confidence::Proved,
        Vec::new(),
    );
    let ctx2 = VerificationContext::new(&lh_before, None, &[], &real, None);
    assert!(!verify_step(&ctx2, &lh_step, 0).passed());
}

#[test]
fn squeeze_requires_an_everywhere_defined_phase() {
    let bad = parse_expr(r"{lim({x},{\infty},{frac({sin({(x-x)^0})},{x})})}");
    assert_limit_rejected(
        bad.clone(),
        Expr::int(0),
        &Domain::real(),
        "undefined phase",
    );
    assert!(solve(&bad, &Opts::new()).is_err());
}
