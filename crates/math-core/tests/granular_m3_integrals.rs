//! Granular M3 integral reasoning: `u`-sub, by-parts, FTC and area chains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, AssignRole, CalcKind, Confidence, Expr, FuncKind, MethodId, Opts, Solution, Step,
    StepDetail, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> Solution {
    let solution = solve(&expression(input), opts).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    solution
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    let rules: Vec<&str> = solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect();
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}: {rules:?}"))
}

fn calculations(step: &Step) -> &[math_core::ast::CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn has_kind(step: &Step, expected: CalcKind) -> bool {
    calculations(step).iter().any(|line| line.kind == expected)
}

fn answer_of(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}

fn antiderivative_of(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Antiderivative { expr, .. } => expr.clone(),
        other => panic!("expected antiderivative, got {other:?}"),
    }
}

#[test]
fn usub_shows_substitution_and_back_substitution() {
    let solution = solved("{integral({frac({2*x},{x^2+4})},{x})}", &Opts::new());
    let forward = step_by_rule(&solution, "integrate_subst_forward");
    assert!(has_kind(
        forward,
        CalcKind::Assign {
            role: AssignRole::SubExpr
        }
    ));
    assert!(has_kind(forward, CalcKind::Deriv));
    let u = Expr::add(vec![Expr::int(4), Expr::pow(Expr::sym("x"), Expr::int(2))]);
    assert_eq!(forward.args.first(), Some(&u));
    assert_eq!(
        forward.args.get(1),
        Some(&Expr::mul(vec![Expr::int(2), Expr::sym("x")]))
    );
    assert_eq!(forward.confidence, Confidence::Proved);

    let back = step_by_rule(&solution, "integrate_subst_back");
    assert_eq!(back.args.first(), Some(&u));
    assert_eq!(back.kind, math_core::ast::StepKind::Conclusion);
    let expected = expression("{ln({x^2+4})}");
    assert_eq!(
        math_core::canon(&antiderivative_of(&solution)).unwrap(),
        math_core::canon(&expected).unwrap()
    );
}

#[test]
fn parts_shows_choice_before_apply() {
    let solution = solved(
        "{integral({x*sin({x})},{x})}",
        &Opts::new().with_method(MethodId::IntegralByParts),
    );
    let choose = step_by_rule(&solution, "integrate_parts_choose");
    assert_eq!(choose.kind, math_core::ast::StepKind::Conclusion);
    assert_eq!(choose.before, choose.after);
    assert_eq!(
        choose.args,
        vec![
            Expr::sym("x"),
            Expr::mul(vec![Expr::func(FuncKind::Sin, vec![Expr::sym("x")])]),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Cos, vec![Expr::sym("x")]),
            ]),
            Expr::int(1),
        ]
    );
    let lines = calculations(choose);
    assert_eq!(lines.len(), 3);
    assert_eq!(
        lines[0].kind,
        CalcKind::Assign {
            role: AssignRole::SubExpr
        }
    );
    assert_eq!(lines[0].lhs, Some(Expr::Symbol(SymbolId::new("u"))));
    assert_eq!(lines[0].chain, vec![Expr::sym("x")]);
    assert_eq!(lines[1].kind, CalcKind::Deriv);
    assert_eq!(lines[1].chain, vec![Expr::int(1)]);
    assert_eq!(lines[2].kind, CalcKind::Antideriv);
    assert_eq!(
        lines[2].chain,
        vec![Expr::mul(vec![
            Expr::int(-1),
            Expr::func(FuncKind::Cos, vec![Expr::sym("x")]),
        ])]
    );

    let index = solution
        .steps
        .iter()
        .position(|step| step.rule.as_str() == "integrate_parts_choose")
        .expect("choose step");
    assert_eq!(
        solution.steps[index + 1].rule.as_str(),
        "integrate_parts_apply"
    );
    assert!(verify(&solution).passed());
}

#[test]
fn definite_shows_endpoint_substitution() {
    let solution = solved("{integral_def({0},{1},{\\e^(2*x)},{x})}", &Opts::new());
    let step = step_by_rule(&solution, "integrate_definite");
    let chain = &calculations(step)[0].chain;
    assert_eq!(calculations(step)[0].kind, CalcKind::ExprChain);
    assert!(chain.len() >= 2, "collapsed chain: {chain:?}");
    assert_eq!(chain.last(), Some(&answer_of(&solution)));
    let head = chain[0].to_string();
    assert!(head.contains("e^(2)"), "missing F(b): {head}");
    assert!(head.contains("e^(2*0)"), "missing F(a): {head}");
    assert_eq!(
        chain.last(),
        Some(&Expr::add(vec![
            Expr::rat(-1, 2),
            Expr::mul(vec![
                Expr::rat(1, 2),
                Expr::pow(Expr::constant(math_core::ast::MathConst::E), Expr::int(2))
            ]),
        ]))
    );
}

#[test]
fn area_without_interior_zeros_uses_one_interval() {
    for (input, answer) in [
        ("{integral_def({0},{2},{x^2},{x})}", Expr::rat(8, 3)),
        ("{integral_def({-1},{1},{1-x^2},{x})}", Expr::rat(4, 3)),
        ("{integral_def({1},{3},{x^2},{x})}", Expr::rat(26, 3)),
    ] {
        let solution = solved(input, &Opts::new().with_area_mode(true));
        assert_eq!(answer_of(&solution), answer);
        assert_eq!(
            solution.steps.last().unwrap().rule.as_str(),
            "area_no_split"
        );
    }
}

#[test]
fn area_shows_ftc_bar_and_piece_evaluation() {
    let solution = solved(
        "{integral_def({0},{3},{3*x-x^2},{x})}",
        &Opts::new().with_area_mode(true),
    );
    assert_eq!(answer_of(&solution), Expr::rat(9, 2));
    let bar = step_by_rule(&solution, "integrate_ftc_bar");
    assert!(matches!(bar.after, Expr::EvalBar { .. }));
    let evaluation = step_by_rule(&solution, "area_no_split");
    assert_eq!(evaluation.before, bar.after);
    let chain = &calculations(evaluation)[0].chain;
    assert_eq!(chain.last(), Some(&Expr::rat(9, 2)));
    assert!(
        chain[0].to_string().contains("1/3"),
        "missing primitive evaluation: {}",
        chain[0]
    );
    assert!(
        solution
            .steps
            .iter()
            .position(|step| step.rule.as_str() == "integrate_ftc_bar")
            < solution
                .steps
                .iter()
                .position(|step| step.rule.as_str() == "area_no_split")
    );
}

#[test]
fn area_negative_piece_uses_magnitude() {
    let solution = solved(
        "{integral_def({-1},{1},{x^3},{x})}",
        &Opts::new().with_area_mode(true),
    );
    assert_eq!(answer_of(&solution), Expr::rat(1, 2));
    let split = step_by_rule(&solution, "area_split_zeros");
    let lines = calculations(split);
    assert!(lines.len() >= 2, "missing piece lines: {lines:?}");
    assert!(lines.iter().all(|line| line.chain.len() >= 2));
    assert!(verify(&solution).passed());
}

#[test]
fn parts_cyclic_stays_one_apply_step() {
    let solution = solved(
        "{integral({\\e^x*sin({x})},{x})}",
        &Opts::new().with_method(MethodId::IntegralByParts),
    );
    assert!(
        solution
            .steps
            .iter()
            .all(|step| step.rule.as_str() != "integrate_parts_choose"),
        "cyclic by-parts needs no LIATE choice"
    );
    assert_eq!(solution.steps[0].rule.as_str(), "integrate_parts_apply");
}

#[test]
fn quadratic_radical_and_trig_power_integrals_emit_multistep_traces() {
    let cases = [
        (
            "{integral({frac({1},{root2({x^2-7})})},{x})}",
            MethodId::IntegralSubstitution,
            "integrate_subst_forward",
        ),
        (
            "{integral({frac({(sin({x}))^2},{(cos({x}))^6})},{x})}",
            MethodId::IntegralSubstitution,
            "integrate_subst_forward",
        ),
        (
            "{integral({frac({1},{(sin({x}))^4*(cos({x}))^2})},{x})}",
            MethodId::IntegralSubstitution,
            "integrate_subst_forward",
        ),
        (
            "{integral({(tan({x}))^3},{x})}",
            MethodId::IntegralByParts,
            "integrate_trig_rewrite",
        ),
        (
            "{integral({(cos({x}))^5},{x})}",
            MethodId::IntegralByParts,
            "integrate_trig_rewrite",
        ),
    ];
    for (input, expected_method, expected_first_rule) in cases {
        let solution = solved(input, &Opts::new());
        assert_eq!(solution.method, expected_method, "method for {input}");
        assert!(
            solution.steps.len() >= 2,
            "expected >=2 steps for {input}, got {}",
            solution.steps.len()
        );
        assert_eq!(
            solution.steps[0].rule.as_str(),
            expected_first_rule,
            "first rule for {input}"
        );
    }

    // `cos^2(x)/sin^4(x)` must use `u = cot(x)` so it introduces no spurious pole at `x = pi/2`.
    let cot_indef = solved(
        "{integral({frac({(cos({x}))^2},{(sin({x}))^4})},{x})}",
        &Opts::new(),
    );
    assert!(cot_indef.steps.len() >= 2);
    assert_eq!(cot_indef.steps[0].rule.as_str(), "integrate_subst_forward");
    let cot_def = solved(
        "{integral_def({frac({\\pi},{4})},{frac({3\\pi},{4})},{frac({(cos({x}))^2},{(sin({x}))^4})},{x})}",
        &Opts::new(),
    );
    assert!(cot_def.steps.len() >= 2);
}
