//! Granular step coverage for parametric equations, inequalities, absolute sums
//! and exponential quadratics.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, CalcLine, Confidence, Expr, Obligation, Opts, Solution, Step, StepDetail, StepKind,
    SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, var: &str) -> Solution {
    let solution = solve(
        &expression(input),
        &Opts::new().with_target_var(SymbolId::new(var)),
    )
    .unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn position(solution: &Solution, rule: &str) -> usize {
    solution
        .steps
        .iter()
        .position(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    &solution.steps[position(solution, rule)]
}

fn calculations(step: &Step) -> &[CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations for {}: {other:?}", step.rule),
    }
}

fn labels(step: &Step) -> Vec<String> {
    calculations(step)
        .iter()
        .filter_map(|line| line.lhs.as_ref().map(std::string::ToString::to_string))
        .collect()
}

fn roots(answer: &Answer) -> Vec<Expr> {
    match answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        other => panic!("expected root set, got {other:?}"),
    }
}

#[test]
fn linear_parametric_equation_groups_the_variable_coefficient() {
    let solution = solved("{k*x-2x=4}", "x");
    let grouped = step_by_rule(&solution, "param_group_var");
    assert_eq!(grouped.kind, StepKind::Transform);
    assert_eq!(grouped.obligation, Obligation::EqAddSub);
    assert_eq!(grouped.after.to_string(), "(k - 2)*x - 4 = 0");
    let split = step_by_rule(&solution, "param_eq_case_split");
    assert_eq!(split.before, grouped.after);
    assert!(position(&solution, "param_group_var") < position(&solution, "param_eq_case_split"));
}

#[test]
fn quadratic_parametric_equation_shows_coefficients_and_discriminant() {
    let solution = solved("{x^2+a*x+1=0}", "x");
    let step = step_by_rule(&solution, "param_quad_discriminant");
    assert_eq!(step.kind, StepKind::Conclusion);
    assert_eq!(step.before, step.after);
    assert_eq!(labels(step), vec!["A", "B", "C", "D"]);
    let lines = calculations(step);
    assert_eq!(lines[0].chain, vec![Expr::int(1)]);
    assert_eq!(lines[1].chain, vec![Expr::sym("a")]);
    assert_eq!(lines[3].chain.last().unwrap().to_string(), "a^2 - 4");
    assert!(
        position(&solution, "param_quad_discriminant") < position(&solution, "param_eq_case_split")
    );
}

#[test]
fn single_branch_quadratic_never_emits_a_bare_calculation_line() {
    let solution = solved("{x^2-2a*x+a^2-1=0}", "x");
    let step = step_by_rule(&solution, "param_quad_discriminant");
    assert_eq!(calculations(step)[3].chain.last().unwrap(), &Expr::int(4));
    for step in &solution.steps {
        if let Some(StepDetail::Calculations(lines)) = &step.detail {
            for line in lines {
                assert!(
                    line.lhs.is_some() || line.formula.is_some() || line.chain.len() > 1,
                    "bare calculation line in {}",
                    step.rule
                );
            }
        }
    }
    let mut found = roots(&solution.answer);
    found.sort();
    assert_eq!(
        found,
        vec![
            Expr::add(vec![Expr::int(-1), Expr::sym("a")]),
            Expr::add(vec![Expr::int(1), Expr::sym("a")])
        ]
    );
}

#[test]
fn constant_discriminant_substitutes_each_sign_into_the_quadratic_formula() {
    let mut solution = solved("{x^2-2a*x+a^2-1=0}", "x");
    let terminal = solution.steps.last().unwrap();
    assert_eq!(terminal.rule.as_str(), "kernel_apply_quadratic_formula");
    let rows = calculations(terminal);
    assert_eq!(rows.len(), 2);
    let results = roots(&solution.answer);
    for (row, root) in rows.iter().zip(results) {
        assert_eq!(row.chain.last(), Some(&root));
        assert!(row.chain.len() >= 2 && row.chain[0].to_string().contains("/2"));
    }
    let Some(StepDetail::Calculations(rows)) = &mut solution.steps.last_mut().unwrap().detail
    else {
        unreachable!()
    };
    rows[0].chain[0] = Expr::int(0);
    assert!(!verify(&solution).passed());
}

#[test]
fn constant_discriminant_distinguishes_double_and_absent_roots() {
    for (input, rule) in [
        ("{x^2-2a*x+a^2=0}", "quad_formula_double_root"),
        ("{x^2-2a*x+a^2+1=0}", "quad_no_real_roots"),
    ] {
        let solution = solved(input, "x");
        let terminal = solution.steps.last().unwrap();
        assert_eq!(terminal.rule.as_str(), rule);
        if rule == "quad_formula_double_root" {
            assert_eq!(
                calculations(terminal)[0].chain.last(),
                Some(&Expr::sym("a"))
            );
        }
    }
}

#[test]
fn quadratic_formula_pairs_each_sign_with_its_root_for_negative_leading_terms() {
    let solution = solved("{-x^2+2a*x-a^2+4=0}", "x");
    let rows = calculations(solution.steps.last().unwrap());
    assert_eq!(rows.len(), 2);
    for (row, root) in rows.iter().zip(roots(&solution.answer)) {
        assert_eq!(row.chain.last(), Some(&root));
        assert!(row.chain.len() > 1);
    }
}

#[test]
fn positive_constant_is_removed_before_splitting_a_literal_square() {
    for (problem, target) in [("{A=pi*r^2}", "r"), ("{\\e*t^2=B}", "t")] {
        let mut solution = solved(problem, target);
        assert_eq!(solution.steps.len(), 2);
        let divide = step_by_rule(&solution, "kernel_divide_leading_coeff");
        assert!(matches!(divide.obligation, Obligation::EqScale { .. }));
        assert!(
            matches!(&divide.detail, Some(StepDetail::DomainGuards(items))
            if matches!(&items[0].constraint, math_core::Constraint::Positive(_)))
        );
        let square = Expr::pow(Expr::sym(target), Expr::int(2));
        assert!(matches!(&divide.after, Expr::Rel(_, l, r) if **l == square || **r == square));
        let Answer::Conditional { branches } = &solution.answer else {
            unreachable!()
        };
        assert_eq!(branches.len(), 3);
        for branch in branches {
            assert!(
                branch
                    .condition
                    .guards()
                    .iter()
                    .all(|g| matches!(g.lhs(), Expr::Symbol(_))),
                "redundant positive multiplier: {}",
                branch.condition
            );
            match branch.condition.guards().iter().next().unwrap().op() {
                math_core::RelOp::Eq => assert_eq!(roots(&branch.answer), [Expr::int(0)]),
                math_core::RelOp::Lt => {
                    assert!(matches!(*branch.answer, Answer::NoSolution { .. }))
                }
                math_core::RelOp::Gt => {
                    let pair = roots(&branch.answer);
                    assert_eq!(pair.len(), 2);
                    assert_eq!(pair[0], Expr::mul(vec![Expr::int(-1), pair[1].clone()]));
                }
                op => panic!("unexpected case: {op:?}"),
            }
        }
        let index = position(&solution, "kernel_divide_leading_coeff");
        solution.steps[index].obligation = Obligation::EqScale {
            factor: Expr::int(0),
        };
        assert!(!verify(&solution).passed());
    }
}

#[test]
fn literal_square_rejects_an_incorrect_quotient_or_a_foreign_pair_of_roots() {
    let mut circle = solved("{A=pi*r^2}", "r");
    let mut corrupted = circle.clone();
    let wrong = expression("{A/2=r^2}");
    corrupted.steps[0].after = wrong.clone();
    corrupted.steps[1].before = wrong.clone();
    corrupted.steps[1].after = wrong;
    assert!(!verify(&corrupted).passed());

    let other = solved("{A=\\e*r^2}", "r");
    circle.answer = other.answer;
    assert!(!verify(&circle).passed());
}

#[test]
fn parametric_inequality_shows_critical_parameter_values() {
    let solution = solved("{a*x>4}", "x");
    let step = step_by_rule(&solution, "ineq_param_critical_values");
    assert_eq!(step.kind, StepKind::Conclusion);
    assert_eq!(step.before, step.after);
    assert_eq!(
        step.obligation,
        Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        }
    );
    assert_eq!(labels(step), vec!["A", "p_0"]);
    let lines = calculations(step);
    assert_eq!(lines[0].chain, vec![Expr::sym("a")]);
    assert_eq!(lines[1].chain, vec![Expr::int(0)]);
    assert!(
        position(&solution, "ineq_param_critical_values")
            < position(&solution, "ineq_param_case_split")
    );
}

#[test]
fn two_modulus_equation_lists_breakpoints() {
    let solution = solved("{abs({x-1})+abs({x+2})=5}", "x");
    let step = step_by_rule(&solution, "abs_sum_critical_points");
    assert_eq!(labels(step), vec!["x_1", "x_2"]);
    let values: Vec<_> = calculations(step)
        .iter()
        .filter(|line| line.lhs.is_some())
        .map(|line| line.chain[0].clone())
        .collect();
    assert_eq!(values, vec![Expr::int(-2), Expr::int(1)]);
    let terminal = solution
        .steps
        .iter()
        .position(|step| matches!(step.obligation, Obligation::DomainFilter { .. }))
        .expect("terminal domain filter");
    assert!(position(&solution, "abs_sum_critical_points") < terminal);
    assert_eq!(roots(&solution.answer), vec![Expr::int(-3), Expr::int(2)]);
}

#[test]
fn exponential_quadratic_shows_discriminant_and_substitution_roots() {
    let solution = solved("{9^x-4*3^x+3=0}", "x");
    let step = step_by_rule(&solution, "exp_quad_roots");
    assert_eq!(step.before, step.after);
    assert_eq!(labels(step), vec!["D", "t_1", "t_2"]);
    let lines = &calculations(step)[1..];
    assert_eq!(lines[0].chain.last().unwrap(), &Expr::int(4));
    assert_eq!(lines[1].chain[0], Expr::int(1));
    assert_eq!(lines[2].chain[0], Expr::int(3));
    assert!(position(&solution, "exp_quad_roots") < position(&solution, "exp_eq_same_base"));
    assert_eq!(roots(&solution.answer), vec![Expr::int(0), Expr::int(1)]);
}
