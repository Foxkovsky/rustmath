//! Integration tests for odd-root evaluation, exact log asymptote filtering,
//! recovered zeros, and transparent function-analysis steps.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{AnalysisMode, Answer, AsymptoteKind, Expr, FuncKind, MathConst, Opts, RelOp};
use math_core::{parse_protocol, solve, to_expr_for_solve};

fn analyze(protocol: &str) -> (math_core::ast::FunctionAnalysis, usize) {
    let node = parse_protocol(protocol).unwrap_or_else(|e| panic!("parse {protocol}: {e}"));
    let expr = to_expr_for_solve(&node).unwrap_or_else(|e| panic!("to_expr {protocol}: {e}"));
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    let solution = solve(&expr, &opts).unwrap_or_else(|e| panic!("solve {protocol}: {e:?}"));
    let step_count = solution.steps.len();
    match solution.answer {
        Answer::FunctionAnalysis(analysis) => (analysis, step_count),
        other => panic!("expected FunctionAnalysis for {protocol}, got {other:?}"),
    }
}

fn has_vertical_at(analysis: &math_core::ast::FunctionAnalysis, point: &Expr) -> bool {
    analysis.asymptotes.iter().any(|a| {
        a.kind == AsymptoteKind::Vertical
            && matches!(&a.expr, Expr::Rel(RelOp::Eq, _, rhs) if rhs.as_ref() == point)
    })
}

#[test]
fn x_over_ln_x_has_vertical_only_at_one_and_three_steps() {
    let (analysis, steps) = analyze("{frac({x},{ln({x})})}");
    assert!(!has_vertical_at(&analysis, &Expr::int(0)), "{analysis:?}");
    assert!(has_vertical_at(&analysis, &Expr::int(1)), "{analysis:?}");
    assert!(steps >= 3, "expected >= 3 steps, got {steps}");
}

#[test]
fn vanishing_factor_suppresses_false_log_vertical_asymptotes() {
    for proto in [
        "{x^3*ln({x})+1}",
        "{x^3*ln({x})+11}",
        "{x*ln({abs({x})})^2}",
    ] {
        let (analysis, _) = analyze(proto);
        assert!(
            !has_vertical_at(&analysis, &Expr::int(0)),
            "false vertical asymptote at 0 for {proto}: {:?}",
            analysis.asymptotes
        );
    }
}

#[test]
fn genuine_log_vertical_asymptotes_are_preserved() {
    let (ln_shift, _) = analyze("{ln({x+2})}");
    assert!(has_vertical_at(&ln_shift, &Expr::int(-2)));

    let (log10_x, _) = analyze("{log10({x})}");
    assert!(has_vertical_at(&log10_x, &Expr::int(0)));

    let (ln_plus_20, _) = analyze("{ln({x})+20}");
    assert!(has_vertical_at(&ln_plus_20, &Expr::int(0)));

    let (ln_abs, _) = analyze("{ln({abs({x})})}");
    assert!(has_vertical_at(&ln_abs, &Expr::int(0)));

    let (recip_ln, _) = analyze("{frac({1},{ln({x})})}");
    assert!(!has_vertical_at(&recip_ln, &Expr::int(0)));
    assert!(has_vertical_at(&recip_ln, &Expr::int(1)));
}

#[test]
fn out_of_domain_log_root_is_not_claimed_as_vertical_asymptote() {
    let (analysis, _) = analyze("{root2({x-5})+ln({x})}");
    assert!(
        !has_vertical_at(&analysis, &Expr::int(0)),
        "0 is strictly outside sqrt(x-5) domain: {:?}",
        analysis.asymptotes
    );
}

#[test]
fn recovers_zeros_for_positive_powers_and_odd_roots() {
    let (sq_ln, _) = analyze("{x^2*ln({x})^2}");
    assert!(sq_ln.x_intercepts.contains(&Expr::int(1)));
    let (abs_ln, _) = analyze("{x*ln({abs({x})})^2}");
    assert!(abs_ln.x_intercepts.contains(&Expr::int(-1)));
    assert!(abs_ln.x_intercepts.contains(&Expr::int(1)));
}

#[test]
fn odd_roots_with_negative_bases_verify_without_error() {
    let (f1, _) = analyze("{root({3},{(x-2)^5})+3}");
    let expected_y = Expr::add(vec![
        Expr::int(3),
        Expr::mul(vec![
            Expr::int(-2),
            Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::int(4)]),
        ]),
    ]);
    assert_eq!(f1.y_intercept, Some(expected_y));
    assert!(f1.domain.constraints.is_empty());
    let (f2, _) = analyze("{root({3},{x^3-x^2})}");
    assert!(f2.x_intercepts.contains(&Expr::int(0)));
    assert!(f2.x_intercepts.contains(&Expr::int(1)));
}

#[test]
fn ln_of_e_times_x_finds_exact_root_and_affine_shift() {
    let inv_e = Expr::pow(Expr::Const(MathConst::E), Expr::int(-1));
    let (analysis, _) = analyze("{ln({\\e*x})}");
    assert!(analysis.x_intercepts.contains(&inv_e));
    assert!(!analysis.x_intercepts.contains(&Expr::Const(MathConst::E)));
    let (shifted, _) = analyze("{ln({\\e*x+2})}");
    assert!(shifted.x_intercepts.contains(&neg(inv_e)));
    let (recip, _) = analyze("{ln({frac({\\e},{x})+2})}");
    assert!(recip.x_intercepts.contains(&neg(Expr::Const(MathConst::E))));
    assert_eq!(analyze("{ln({(\\e+1)*x})}").0.domain.constraints.len(), 1);
}

#[test]
fn power_pole_and_transcendental_offset_respect_domain() {
    for proto in [
        "{frac({1},{x})+root2({x-5})}",
        "{root2({x-\\pi})+ln({x})}",
        "{root2({x-\\pi^2})+ln({x})}",
        "{root2({ln({x})})}",
    ] {
        let (an, _) = analyze(proto);
        assert!(
            !has_vertical_at(&an, &Expr::int(0)),
            "{proto}: {:?}",
            an.asymptotes
        );
    }
    assert!(
        !analyze("{x*ln({x})+frac({1},{x})}")
            .0
            .domain
            .constraints
            .is_empty()
    );

    for proto in [
        "{ln({-x^2})}",
        "{ln({x})+root2({-x})}",
        "{frac({x-1},{ln({x})})}",
        "{ln({x-2*abs({x})})}",
    ] {
        let (an, _) = analyze(proto);
        assert!(
            an.asymptotes.is_empty(),
            "false vertical asymptote for {proto}: {:?}",
            an.asymptotes
        );
    }
    let (x2_abs, _) = analyze("{ln({x^2-abs({x})})}");
    assert!(
        !has_vertical_at(&x2_abs, &Expr::int(0)),
        "false vertical asymptote at 0 for ln(x^2-abs(x)): {:?}",
        x2_abs.asymptotes
    );
    let cot_node = parse_protocol("{ln({x})+cot({x-x})}").unwrap();
    let cot_expr = to_expr_for_solve(&cot_node).unwrap();
    if let Ok(sol) = solve(
        &cot_expr,
        &Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties),
    ) && let Answer::FunctionAnalysis(an) = sol.answer
    {
        assert!(
            an.asymptotes.is_empty(),
            "false asymptotes: {:?}",
            an.asymptotes
        );
    }
    assert!(has_vertical_at(
        &analyze("{x^(frac({-2},{3}))}").0,
        &Expr::int(0)
    ));
}

fn neg(e: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), e])
}
