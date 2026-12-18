//! End-to-end regressions for independently checked algebra and calculus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{AnalysisMode, Answer, Confidence, Constraint, Expr, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};
const CASES: &[&str] = &[
    r"{x^8-9*x^4+18=0}",
    r"{x^6-3*x^3-10=0}",
    r"{frac({1},{root2({2})-root({3},{2})})}",
    r"{frac({4-3*root2({2})},{(root({4},{2})-root({4},{8}))^2})}",
    r"{frac({(root({3},{9})+root2({3}))^2},{root({3},{3})+2*root({6},{3})+1})}",
    r"{root2({frac({1-cos({deg({246})})},{1+cos({deg({246})})})})}",
    r"{log({tan({deg({22})})},{10})+log({tan({deg({68})})},{10})}",
    r"{7^(x^3-4*x-2)>frac({1},{49})}",
    r"{log({x^2-8*x},{frac({1},{3})})+2>=0}",
    r"{system({>({abs({3*x+1})},{0})},{<({abs({3*x+1})},{frac({1},{3})})})}",
    r"{derivation_diff({x},{ln({abs({5*x-2})})})}",
    r"{lim({h},{0},{frac({root2({x+h})-root2({x})},{h})})}",
    r"{lim({x},{+\infty},{(cos({frac({1},{x})}))^x})}",
    r"{lim({n},{\infty},{frac({2^n},{3^n-5})})}",
    r"{integral({frac({1},{root({3},{x})-x})},{x})}",
    r"{integral_def({1},{5},{frac({1},{root({3},{x-2})})},{x})}",
    r"{sigma_def({n},{1},{\infty},{frac({n},{factorial({n+1})})})}",
    r"{frac({x},{(x^2+1)^(frac({3},{2}))})}",
    r"{frac({1},{x})+frac({2},{x^2})-frac({4},{x^3})}",
    r"{det({mat({mat_row({frac({1+t^2},{1-t^2})},{frac({2*t},{1-t^2})})},{mat_row({frac({2*t},{1-t^2})},{frac({1+t^2},{1-t^2})})})})}",
    r"{det({mat({mat_row({1},{log({a},{b})})},{mat_row({log({b},{a})},{1})})})}",
    r"{(mat({mat_row({a},{b})},{mat_row({c},{d})}))^(-1)}",
    r"{(mat({mat_row({4},{3},{-3})},{mat_row({2},{3},{-2})},{mat_row({4},{4},{-3})}))^6}",
    r"{taylor({(1+z)^a},{z},{0},{5})}",
    r"{taylor({frac({1},{root2({9+z^2})})},{z},{0},{5})}",
    r"{taylor({ln({z+root2({1+z^2})})},{z},{0},{5})}",
    r"{derivation_diff({x},{y})=frac({3*y},{x})+x}",
    r"{system({=({derivation_diff({t},{x})},{y-x})},{=({derivation_diff({t},{y})},{y-2*x})},{=({function({x},{0})},{1})},{=({function({y},{0})},{1})})}",
    r"{system({=({derivation_diff({t},{x})},{2*x-5*y})},{=({derivation_diff({t},{y})},{5*x-6*y})})}",
];

fn checked(id: usize) -> Solution {
    let text = CASES[id - 1];
    let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let opts = if matches!(id, 18 | 19) {
        Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
    } else {
        Opts::new()
    };
    let s = solve(&input, &opts).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    assert_eq!(s.confidence, Confidence::Proved, "{text}");
    let report = verify(&s);
    assert!(report.passed(), "{text}: {report:?}");
    s
}
#[test]
fn cross_domain_certificates() {
    for id in 1..=CASES.len() {
        let s = checked(id);
        match id {
            4 => assert_eq!(s.answer, Answer::Expr(Expr::int(-1))),
            5 => assert_eq!(s.answer, Answer::Expr(Expr::int(3))),
            7 | 14 => assert_eq!(s.answer, Answer::Expr(Expr::int(0))),
            12 => assert!(
                s.domain
                    .constraints
                    .contains(&Constraint::Positive(Expr::sym("x")))
            ),
            13 => assert_eq!(s.answer, Answer::Expr(Expr::int(1))),
            _ => {}
        }
    }
}
#[test]
fn repeated_or_missing_radical_roots_fail() {
    for id in [1, 2] {
        let mut s = checked(id);
        let Answer::RootSet { roots, .. } = &mut s.answer else {
            panic!()
        };
        assert_eq!(roots.len(), if id == 1 { 4 } else { 2 });
        roots[0] = roots[1].clone();
        assert!(!verify(&s).passed());
    }
}
#[test]
fn turning_points_must_be_complete() {
    let mut s = checked(18);
    let Answer::FunctionAnalysis(a) = &mut s.answer else {
        panic!()
    };
    assert_eq!(
        (
            a.critical_points.len(),
            a.extrema.len(),
            a.inflection_points.len()
        ),
        (2, 2, 3)
    );
    a.inflection_points.pop();
    assert!(!verify(&s).passed());
}
