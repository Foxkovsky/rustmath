//! Granular derivation spine for conics, combinatorics, series and vectors.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, Expr, FuncKind, MethodId, Obligation, Opts, Solution, Step, StepDetail,
    StepKind, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed(), "{problem}");
    solution
}

fn rules(solution: &Solution) -> Vec<&str> {
    solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect()
}

fn lines(step: &Step) -> &[math_core::ast::CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn answer(solution: &Solution) -> &Expr {
    match &solution.answer {
        Answer::Expr(value) => value,
        other => panic!("expected expression answer, got {other:?}"),
    }
}

#[test]
fn conic_emits_three_distinct_rules() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::ConicSection);
    let solution = solved(&expression("{x^2+2*x+y^2-3=0}"), &opts);
    assert_eq!(
        rules(&solution),
        [
            "conic_invariants",
            "conic_complete_square",
            "conic_classify_canonical"
        ]
    );
    let kinds: Vec<StepKind> = solution.steps.iter().map(|step| step.kind).collect();
    assert_eq!(
        kinds,
        [
            StepKind::Conclusion,
            StepKind::Transform,
            StepKind::Conclusion
        ]
    );
    assert_eq!(solution.steps[0].obligation, Obligation::EqAddSub);
    assert!(matches!(
        solution.steps[2].obligation,
        Obligation::ConicCheck
    ));
    let names: Vec<&str> = lines(&solution.steps[0])
        .iter()
        .filter_map(|line| line.lhs.as_ref())
        .filter_map(|lhs| match lhs {
            Expr::Symbol(name) => Some(name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(names, ["I_2", "Δ"]);
}

#[test]
fn conic_parameter_arithmetic() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::ConicSection);
    for (input, name, value) in [
        ("{x^2+y^2-4x+6y-3=0}", "r", 4),
        ("{x^2+y^2+2x-8y-8=0}", "r", 5),
        ("{frac({x^2},{9})+frac({y^2},{4})=1}", "c", 5),
        ("{frac({x^2},{16})-frac({y^2},{9})=1}", "c", 25),
        ("{y^2=8x}", "p", 2),
    ] {
        let solution = solved(&expression(input), &opts);
        let rows = lines(solution.steps.last().unwrap());
        let row = rows
            .iter()
            .find(|line| line.lhs == Some(Expr::Symbol(SymbolId::new(name))))
            .unwrap();
        assert!(row.chain.len() >= 2, "{input}");
        let mut result = row.chain.last().unwrap().clone();
        if name == "c" {
            result = math_core::canon::canon(&Expr::pow(result, Expr::int(2))).unwrap();
            assert!(
                rows.iter()
                    .any(|line| line.lhs == Some(Expr::Symbol(SymbolId::new("e"))))
            );
        }
        assert_eq!(result, Expr::int(value), "{input}");
    }
}

#[test]
fn cubic_critical_arithmetic() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    let solution = solved(&expression("{x^3-3x}"), &opts);
    let rows = lines(&solution.steps[1]);
    assert!(
        rows.iter()
            .any(|line| line.chain.last() == Some(&expression("{6x}")))
    );
    for x in [-1, 1] {
        assert!(rows.iter().any(|line| line.chain.last()
            == Some(&Expr::rel(
                math_core::RelOp::Eq,
                Expr::Symbol(SymbolId::new("x")),
                Expr::int(x)
            ))));
    }
}

#[test]
fn binomial_derivation_is_chronological() {
    let problem = Expr::func(FuncKind::Choose, vec![Expr::int(10), Expr::int(4)]);
    let solution = solved(
        &problem,
        &Opts::new().with_method(MethodId::CombinatoricsEval),
    );
    assert_eq!(
        rules(&solution),
        [
            "comb_factorial_formula",
            "comb_cancel_factors",
            "comb_choose_perm_eval"
        ]
    );
    assert!(
        solution.steps[0]
            .after
            .to_string()
            .contains("factorial(10)")
    );
    assert!(!solution.steps[1].after.to_string().contains("factorial"));
    assert!(matches!(solution.steps[1].after, Expr::Mul(_)));
    assert_eq!(
        math_core::canon::canon(&solution.steps[1].after).unwrap(),
        Expr::int(210)
    );
    assert_eq!(answer(&solution), &Expr::int(210));
    let chain = &lines(&solution.steps[2])[0].chain;
    assert!(chain.len() >= 2, "collapsed multiplication: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(210)));
}

#[test]
fn factorial_derivation_expands_then_evaluates() {
    let problem = Expr::func(FuncKind::Factorial, vec![Expr::int(5)]);
    let solution = solved(
        &problem,
        &Opts::new().with_method(MethodId::CombinatoricsEval),
    );
    assert_eq!(
        rules(&solution),
        ["comb_factorial_expand", "comb_factorial_eval"]
    );
    assert_eq!(solution.steps[0].after.to_string(), "2*3*4*5");
    assert_eq!(answer(&solution), &Expr::int(120));
}

#[test]
fn geometric_series_reports_first_term_ratio_and_sum() {
    let problem = Expr::sum(
        Expr::pow(Expr::int(3), Expr::mul(vec![Expr::int(-1), Expr::sym("k")])),
        SymbolId::new("k"),
        Expr::int(1),
        Expr::infinity(),
    );
    let solution = solved(&problem, &Opts::new());
    assert_eq!(
        rules(&solution),
        ["series_geometric_params", "series_convergence_test"]
    );
    let detail = &solution.steps[0].detail;
    assert!(
        matches!(detail, Some(StepDetail::Calculations(_))),
        "geometric series kept a constant-limit subproof: {detail:?}"
    );
    let lines = lines(&solution.steps[0]);
    let names: Vec<&str> = lines
        .iter()
        .filter_map(|line| line.lhs.as_ref())
        .filter_map(|lhs| match lhs {
            Expr::Symbol(name) => Some(name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(names, ["a_1", "r", "S"]);
    let values: Vec<&Expr> = lines.iter().filter_map(|line| line.chain.last()).collect();
    assert_eq!(
        values,
        [&Expr::rat(1, 3), &Expr::rat(1, 3), &Expr::rat(1, 2)]
    );
}

#[test]
fn dot_product_preserves_component_products() {
    let problem = Expr::mul(vec![
        Expr::matrix(vec![vec![Expr::int(2), Expr::int(-1), Expr::int(3)]]),
        Expr::matrix(vec![vec![Expr::int(1), Expr::int(4), Expr::int(-2)]]),
    ]);
    let solution = solved(&problem, &Opts::new().with_method(MethodId::VectorOps));
    assert_eq!(answer(&solution), &Expr::int(-8));
    let chain = &lines(&solution.steps[1])[0].chain;
    assert_eq!(chain.len(), 3, "unexpected dot chain: {chain:?}");
    let Expr::Add(products) = &chain[0] else {
        panic!("raw dot sum is not an addition: {:?}", chain[0]);
    };
    assert_eq!(products.len(), 3);
    assert!(products.iter().all(|item| matches!(item, Expr::Mul(_))));
    assert_eq!(chain[1].to_string(), "2 - 4 - 6");
    assert_eq!(chain[2], Expr::int(-8));
}

#[test]
fn dot_product_degenerate_vectors_have_no_duplicate_chain_entries() {
    let problem = Expr::mul(vec![
        Expr::matrix(vec![vec![Expr::int(0), Expr::int(0)]]),
        Expr::matrix(vec![vec![Expr::int(0), Expr::int(0)]]),
    ]);
    let solution = solved(&problem, &Opts::new().with_method(MethodId::VectorOps));
    assert_eq!(answer(&solution), &Expr::int(0));
    if let Some(StepDetail::Calculations(calc_lines)) = &solution.steps.last().unwrap().detail {
        for line in calc_lines {
            for pair in line.chain.windows(2) {
                assert_ne!(
                    pair[0], pair[1],
                    "duplicate entry in dot chain: {:?}",
                    line.chain
                );
            }
        }
    }
}
