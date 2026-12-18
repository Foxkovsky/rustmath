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

#[test]
fn forged_radical_multiplicity_fails() {
    let mut s = checked(1);
    let Answer::RootSet { roots, .. } = &mut s.answer else {
        panic!()
    };
    roots[0].multiplicity = 2;
    assert!(!verify(&s).passed());
}

#[test]
fn surplus_radical_root_fails() {
    let mut s = checked(2);
    let Answer::RootSet { roots, .. } = &mut s.answer else {
        panic!()
    };
    roots.push(roots[0].clone());
    assert!(!verify(&s).passed());
}

#[test]
fn real_certificates_reject_complex_domain() {
    let mut leaked = vec![];
    for id in [1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19] {
        let mut s = checked(id);
        s.domain.base_set = math_core::ast::BaseSet::Complex;
        if verify(&s).passed() {
            leaked.push(id);
        }
    }
    assert!(leaked.is_empty(), "{leaked:?}");
}

#[test]
fn forged_turning_point_domain_fails() {
    let mut s = checked(18);
    let Answer::FunctionAnalysis(a) = &mut s.answer else {
        panic!()
    };
    a.domain.insert(Constraint::NonNegative(Expr::sym("x")));
    assert!(!verify(&s).passed());
}

#[test]
fn required_real_guards_cannot_be_removed() {
    let mut leaked = vec![];
    for id in [9, 11, 12, 15, 18, 19] {
        let mut s = checked(id);
        s.domain.constraints.clear();
        if verify(&s).passed() {
            leaked.push(id);
        }
    }
    assert!(leaked.is_empty(), "{leaked:?}");
}

#[test]
fn horizontal_asymptote_must_be_accounted_for() {
    let mut s = checked(18);
    let Answer::FunctionAnalysis(a) = &mut s.answer else {
        panic!()
    };
    assert_eq!(a.asymptotes.len(), 1);
    a.asymptotes.clear();
    assert!(!verify(&s).passed());
}

#[test]
fn improper_integral_requires_correct_split_and_primitive() {
    for index in 0..=1 {
        let mut s = checked(16);
        let step = s.steps.last_mut().unwrap();
        step.args[index] = if index == 1 {
            Expr::int(3)
        } else {
            Expr::sym("x")
        };
        assert!(!verify(&s).passed(), "witness {index}");
    }
}

#[test]
fn rational_pole_is_mandatory() {
    let mut s = checked(19);
    let Answer::FunctionAnalysis(a) = &mut s.answer else {
        panic!()
    };
    a.asymptotes
        .retain(|line| line.kind != math_core::ast::AsymptoteKind::Vertical);
    assert!(!verify(&s).passed());
}

#[test]
fn negative_half_angle_and_zero_denominator_fail() {
    let mut s = checked(6);
    let Answer::Expr(tangent) = &s.answer else {
        panic!()
    };
    let wrong = Expr::mul(vec![Expr::int(-1), tangent.clone()]);
    s.answer = Answer::Expr(wrong.clone());
    s.steps.last_mut().unwrap().after = wrong;
    assert!(!verify(&s).passed());

    let zero = r"{frac({1},{root({3},{2})-root({6},{4})})}";
    let input = to_expr_for_solve(&parse_protocol(zero).unwrap()).unwrap();
    assert!(solve(&input, &Opts::new()).is_err());
}

#[test]
fn an_extra_constraint_cannot_exclude_the_intersection() {
    let mut s = checked(10);
    s.domain.insert(Constraint::Positive(Expr::sym("x")));
    assert!(!verify(&s).passed());
}

#[test]
fn odd_root_split_is_anchored() {
    let mut s = checked(16);
    s.steps[0].args[0] = Expr::int(3);
    assert!(!verify(&s).passed());
}

#[test]
fn symmetric_odd_root_integral_vanishes() {
    let input = r"{integral_def({-2},{2},{frac({1},{root({3},{x})})},{x})}";
    let expr = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
    let s = solve(&expr, &Opts::new()).unwrap();
    assert!(verify(&s).passed());
    assert_eq!(s.answer, Answer::Expr(Expr::int(0)));
}

#[test]
fn public_certificates_cannot_reuse_internal_atom_names() {
    let mut s = checked(13);
    let mut forged = Expr::add(vec![Expr::int(1), Expr::sym("\u{1}pi")]);
    if let Expr::Add(items) = &mut forged {
        items.push(Expr::mul(vec![
            Expr::int(-1),
            Expr::constant(math_core::MathConst::Pi),
        ]));
    }
    s.answer = Answer::Expr(forged.clone());
    assert!(!verify(&s).passed());
    s.steps.last_mut().unwrap().after = forged;
    assert!(!verify(&s).passed());
}
