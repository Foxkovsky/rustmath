//! Granular function-analysis and derivative-rule step chains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, CalcKind, CalcLine, Confidence, Expr, LimitDir, Obligation, Opts, RelOp,
    Solution, Step, StepDetail, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> Solution {
    let solution = solve(&expression(input), opts).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn analysis_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}

fn rules(solution: &Solution) -> Vec<&str> {
    solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect()
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn calculations(step: &Step) -> &[CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn answer_expr(solution: &Solution) -> &Expr {
    match &solution.answer {
        Answer::Expr(expr) => expr,
        other => panic!("expected expression answer: {other:?}"),
    }
}

#[test]
fn function_analysis_splits_into_three_textbook_steps() {
    for input in ["{y=x^3-6*x^2+9*x}", "{y=(2*x-1)/(x+3)}", "{y=ln({x+2})}"] {
        let solution = solved(input, &analysis_opts());
        assert_eq!(
            rules(&solution),
            [
                "func_domain_intercepts",
                "func_deriv_extrema",
                "func_analyze_properties"
            ],
            "{input}"
        );
        assert!(
            matches!(solution.answer, Answer::FunctionAnalysis(_)),
            "{input}"
        );
    }
}

#[test]
fn intercept_step_lists_f_of_zero_and_roots() {
    let solution = solved("{y=x^2-4}", &analysis_opts());
    let step = step_by_rule(&solution, "func_domain_intercepts");
    let lines = calculations(step);
    assert_eq!(lines.len(), 3, "expected f(0) plus two roots: {lines:?}");
    assert_eq!(lines[0].lhs, Some(Expr::Symbol(SymbolId::new("f_0"))));
    assert_eq!(lines[0].chain, vec![Expr::int(-4)]);
    assert_eq!(lines[1].lhs, Some(Expr::Symbol(SymbolId::new("x_1"))));
    assert!(lines.iter().all(|line| line.kind == CalcKind::ExprChain));
}

#[test]
fn derivative_step_carries_verified_deriv_line() {
    let solution = solved("{y=x^2-4}", &analysis_opts());
    let step = step_by_rule(&solution, "func_deriv_extrema");
    let line = calculations(step)
        .iter()
        .find(|line| line.kind == CalcKind::Deriv)
        .expect("derivative calculation line");
    assert!(line.formula.is_some());
    assert!(!line.chain.is_empty());
}

#[test]
fn quadratic_analysis_solves_for_the_vertex_and_checks_curvature() {
    for (input, x, y, curvature, op) in [
        ("{x^2-4*x+3}", 2, -1, 2, RelOp::Gt),
        ("{y=x^2+8*x+7}", -4, -9, 2, RelOp::Gt),
        ("{-2*x^2+4*x+1}", 1, 3, -4, RelOp::Lt),
    ] {
        let solution = solved(input, &analysis_opts());
        let lines = calculations(step_by_rule(&solution, "func_analyze_properties"));
        let [zero, root, value, second, sign] = lines else {
            panic!("missing vertex calculation: {lines:?}");
        };
        assert!(matches!(&zero.chain[..], [Expr::Rel(RelOp::Eq, _, r)] if **r == Expr::int(0)));
        assert_eq!(root.lhs, Some(Expr::sym("x")));
        assert_eq!(root.chain.last(), Some(&Expr::int(x)));
        assert_eq!(
            value.lhs,
            Some(Expr::func_call(SymbolId::new("f"), 0, vec![Expr::int(x)]))
        );
        assert_eq!(value.chain.last(), Some(&Expr::int(y)));
        assert_eq!(value.chain.len(), 2);
        assert_eq!(second.chain, [Expr::int(curvature)]);
        assert!(matches!(&sign.chain[..], [Expr::Rel(s, _, _)] if *s == op));
        reject_forged_lines(&solution, lines.len());
        let mut missing = solution;
        let Answer::FunctionAnalysis(a) = &mut missing.answer else {
            panic!("analysis")
        };
        a.extrema.clear();
        a.critical_points.clear();
        missing.steps.last_mut().unwrap().detail = None;
        assert!(!verify(&missing).passed(), "missing vertex: {input}");
    }
}

#[test]
fn absolute_corner_shows_both_slopes_even_for_a_negative_inner_slope() {
    for (input, slope) in [("{abs({x-2})-1}", 1), ("{abs({6-3*x})-1}", 3)] {
        let solution = solved(input, &analysis_opts());
        let lines = calculations(step_by_rule(&solution, "func_analyze_properties"));
        let [left, right, value] = lines else {
            panic!("missing corner: {lines:?}")
        };
        for (line, dir, expected) in [
            (left, LimitDir::Left, -slope),
            (right, LimitDir::Right, slope),
        ] {
            let derivative = Expr::func_call(SymbolId::new("f"), 1, vec![Expr::sym("x")]);
            assert_eq!(
                line.lhs,
                Some(Expr::limit(
                    derivative,
                    Some(SymbolId::new("x")),
                    Expr::int(2),
                    dir
                ))
            );
            assert_eq!(line.chain, [Expr::int(expected)]);
        }
        assert_eq!(value.chain.last(), Some(&Expr::int(-1)));
        reject_forged_lines(&solution, lines.len());
    }
}

fn reject_forged_lines(solution: &Solution, count: usize) {
    for i in 0..count {
        let mut altered = solution.clone();
        let Some(StepDetail::Calculations(rows)) = &mut altered.steps.last_mut().unwrap().detail
        else {
            panic!("missing calculations")
        };
        rows[i].chain = vec![Expr::int(99)];
        assert!(!verify(&altered).passed(), "unverified line {i}");
    }
}

#[test]
fn log_analysis_takes_the_limit_only_from_inside_its_domain() {
    let var = SymbolId::new("x");
    for (input, pole, valid, forbidden) in [
        ("{ln({x+2})}", -2, LimitDir::Right, LimitDir::Left),
        ("{ln({6-2*x})}", 3, LimitDir::Left, LimitDir::Right),
    ] {
        let solution = solved(input, &analysis_opts());
        let lines = calculations(step_by_rule(&solution, "func_analyze_properties"));
        let formula = |dir| Expr::limit(expression(input), Some(var.clone()), Expr::int(pole), dir);
        assert_eq!(lines.len(), 1);
        assert_eq!(lines[0].formula, Some(formula(valid)));
        assert_eq!(lines[0].chain, [Expr::neg_infinity()]);
        for dir in [forbidden, LimitDir::Both, valid] {
            let mut forged = solution.clone();
            let Some(StepDetail::Calculations(rows)) = &mut forged.steps.last_mut().unwrap().detail
            else {
                panic!("missing logarithmic limit");
            };
            rows[0].formula = Some(formula(dir));
            if dir == valid {
                rows[0].chain = vec![Expr::infinity()];
            }
            assert!(!verify(&forged).passed(), "{input}: {dir:?}");
        }
        let mut missing = solution;
        missing.steps.last_mut().unwrap().detail = None;
        let Answer::FunctionAnalysis(a) = &mut missing.answer else {
            panic!("missing analysis");
        };
        a.asymptotes.clear();
        assert!(!verify(&missing).passed(), "missing pole: {input}");
    }
}

#[test]
fn rational_analysis_explains_both_sides_of_the_pole_and_both_tails() {
    let input = "{frac({x+1},{x-2})}";
    let solution = solved(input, &analysis_opts());
    let lines = calculations(step_by_rule(&solution, "func_analyze_properties"));
    let [split, left, right, low, high] = lines else {
        panic!("expected polynomial division and four limits: {lines:?}");
    };
    assert_eq!(split.chain.first(), Some(&expression(input)));
    let divided = split.chain.last().unwrap();
    assert!(matches!(divided, Expr::Add(_)), "{divided}");
    for (line, point, dir, expected) in [
        (left, Expr::int(2), LimitDir::Left, Expr::neg_infinity()),
        (right, Expr::int(2), LimitDir::Right, Expr::infinity()),
        (low, Expr::neg_infinity(), LimitDir::Both, Expr::int(1)),
        (high, Expr::infinity(), LimitDir::Both, Expr::int(1)),
    ] {
        assert_eq!(
            line.kind,
            CalcKind::Limit {
                indeterminate: None
            }
        );
        assert_eq!(
            line.formula,
            Some(Expr::limit(
                divided.clone(),
                Some(SymbolId::new("x")),
                point,
                dir
            ))
        );
        assert_eq!(line.chain, [expected]);
        assert_eq!(line.confidence, Confidence::Proved);
    }
}

#[test]
fn rational_analysis_rejects_missing_or_unrelated_asymptotes() {
    let original = solved("{y=(x+1)/(x-2)}", &analysis_opts());
    for index in 0..2 {
        let mut missing = original.clone();
        let Answer::FunctionAnalysis(analysis) = &mut missing.answer else {
            panic!("analysis")
        };
        analysis.asymptotes.remove(index);
        missing.steps.last_mut().unwrap().detail = None;
        assert!(!verify(&missing).passed(), "missing asymptote {index}");
    }
    let other = solved("{y=(2x-1)/(x+3)}", &analysis_opts());
    let mut unrelated = original.clone();
    unrelated.steps.last_mut().unwrap().detail = other.steps.last().unwrap().detail.clone();
    assert!(
        !verify(&unrelated).passed(),
        "a correct calculation for another function"
    );
    for index in 0..5 {
        let mut forged = original.clone();
        let Some(StepDetail::Calculations(lines)) = &mut forged.steps.last_mut().unwrap().detail
        else {
            panic!("missing asymptote details");
        };
        *lines[index].chain.last_mut().unwrap() = if index == 1 {
            Expr::infinity()
        } else {
            Expr::int(99)
        };
        assert!(!verify(&forged).passed(), "corrupted calculation {index}");
    }
}

#[test]
fn rational_analysis_keeps_a_hole_separate_from_a_remaining_pole() {
    let solution = solved("{y=((x+1)*(x-3))/((x-2)*(x-3))}", &analysis_opts());
    let Answer::FunctionAnalysis(analysis) = &solution.answer else {
        panic!("analysis")
    };
    assert_eq!(analysis.asymptotes.len(), 2);
    let lines = calculations(step_by_rule(&solution, "func_analyze_properties"));
    assert!(matches!(&lines[1].formula, Some(Expr::Limit {point, ..}) if **point == Expr::int(2)));
    let mut unguarded = solution.clone();
    let Answer::FunctionAnalysis(a) = &mut unguarded.answer else {
        panic!("analysis")
    };
    a.domain.constraints.clear();
    assert!(!verify(&unguarded).passed());
}

#[test]
fn cancelled_factor_stays_excluded_without_becoming_a_pole() {
    let reduced = solved("{y=(x^2-1)/(x-1)}", &analysis_opts());
    let Answer::FunctionAnalysis(analysis) = &reduced.answer else {
        panic!("analysis")
    };
    assert!(analysis.asymptotes.is_empty());
    assert!(!analysis.domain.constraints.is_empty());
    assert!(
        step_by_rule(&reduced, "func_analyze_properties")
            .detail
            .is_none()
    );
    let negative = solved("{y=(x+1)/(2-x)}", &analysis_opts());
    let lines = calculations(step_by_rule(&negative, "func_analyze_properties"));
    assert_eq!(lines[1].chain, [Expr::infinity()]);
    assert_eq!(lines[2].chain, [Expr::neg_infinity()]);
    assert_eq!(lines[3].chain, [Expr::int(-1)]);
}

#[test]
fn quotient_rule_shows_evaluated_terms_before_simplifying() {
    let solution = solved("{derivation_prime({frac({ln({x})},{x})})}", &Opts::new());
    assert_eq!(
        rules(&solution),
        ["deriv_quotient", "deriv_eval_terms", "deriv_simplify"]
    );
    let evaluated = step_by_rule(&solution, "deriv_eval_terms");
    assert_eq!(evaluated.obligation, Obligation::DerivStep);
    assert_ne!(&evaluated.after, answer_expr(&solution));
    assert_ne!(&evaluated.before, &evaluated.after);
    let final_step = step_by_rule(&solution, "deriv_simplify");
    assert_eq!(final_step.after, *answer_expr(&solution));
    assert_eq!(final_step.obligation, Obligation::DerivativeCheck);
}

#[test]
fn sum_rule_uses_multi_term_wording_without_extra_step() {
    let solution = solved("{derivation_prime({x^3+2*x})}", &Opts::new());
    assert_eq!(rules(&solution), ["deriv_sum", "deriv_simplify"]);
}
