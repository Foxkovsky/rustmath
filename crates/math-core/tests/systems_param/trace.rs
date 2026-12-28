//! A correct determinant by itself does not identify a system or the replaced column.
use super::*;
use math_core::ast::{CalcKind, MatrixStepKind, StepDetail, StepKind};

const DIRECT: &str = "{system({a*x+b*y=2},{x+y=3})}";
const RECIP: &str = "{system({frac({1},{x})+frac({1},{y})=a},{frac({1},{x})-frac({1},{y})=b})}";

#[test]
fn the_three_minors_are_computed_once_before_the_cases() {
    for (input, reciprocal) in [(DIRECT, false), (RECIP, true), (FLAGSHIP, false)] {
        let s = solve_system(input, &["x", "y"]);
        assert!(verify(&s).passed());
        let [prep, split] = s.steps.as_slice() else {
            panic!("missing matrix step for {input}")
        };
        assert_eq!(prep.before, expr(input));
        assert_eq!(prep.kind, StepKind::Transform);
        assert!(matches!(
            prep.obligation,
            Obligation::MatrixStep {
                kind: MatrixStepKind::AugmentSystem
            }
        ));
        assert_eq!(prep.after, split.before);
        assert_eq!(split.before, split.after);
        assert!(matches!(split.detail, Some(StepDetail::CaseSplit { .. })));
        let Expr::Matrix(rows) = &prep.after else {
            panic!("missing augmented matrix")
        };
        let Some(StepDetail::Calculations(lines)) = &prep.detail else {
            panic!("minors")
        };
        assert_eq!(lines.len(), 3);
        assert_eq!(
            prep.args,
            ["x", "y"].map(|v| if reciprocal {
                Expr::pow(Expr::sym(v), Expr::int(-1))
            } else {
                Expr::sym(v)
            })
        );
        for (i, (line, [l, r])) in lines.iter().zip([[0, 1], [2, 1], [0, 2]]).enumerate() {
            assert_eq!(line.kind, CalcKind::Det);
            let block = rows
                .iter()
                .map(|row| vec![row[l].clone(), row[r].clone()])
                .collect();
            assert_eq!(line.formula, Some(Expr::det(Expr::Matrix(block))));
            assert_eq!(
                line.lhs,
                Some(Expr::sym(["Delta", "Delta_1", "Delta_2"][i]))
            );
            assert_eq!(line.confidence, Confidence::Proved);
        }
    }
}

#[test]
fn parameter_minors_show_the_products_before_the_value() {
    let simple = solve_system("{system({a*x+2*y=3},{x+y=1})}", &["x", "y"]);
    let Some(StepDetail::Calculations(work)) = &simple.steps[0].detail else {
        panic!("missing minors");
    };
    assert!(work[1].chain.len() >= 2);
    assert_eq!(work[1].chain.last(), Some(&Expr::int(1)));
    let source = solve_system("{system({a*x+2*y=3},{x+4*y=5})}", &["x", "y"]);
    assert!(verify(&source).passed());
    let Some(StepDetail::Calculations(lines)) = &source.steps[0].detail else {
        panic!("missing minors");
    };
    let [a, b, c, d] = [3, 2, 5, 4].map(Expr::int);
    let products = Expr::add(vec![
        Expr::mul(vec![a, d]),
        Expr::mul(vec![Expr::int(-1), b, c]),
    ]);
    assert_eq!(lines[1].chain.first(), Some(&products));
    assert_eq!(lines[1].chain.last(), Some(&Expr::int(2)));
    for (i, line) in lines.iter().enumerate() {
        if i == 1 {
            assert!(line.chain.len() >= 2);
            let mut shortened = source.clone();
            let Some(StepDetail::Calculations(work)) = &mut shortened.steps[0].detail else {
                panic!("missing minors");
            };
            work[i].chain = vec![line.chain.last().unwrap().clone()];
            assert!(!verify(&shortened).passed());
        }
        for j in 0..line.chain.len() {
            let mut bad = source.clone();
            let Some(StepDetail::Calculations(work)) = &mut bad.steps[0].detail else {
                panic!("missing minors");
            };
            work[i].chain[j] = Expr::int(77);
            assert!(!verify(&bad).passed(), "minor {i}, node {j}");
        }
    }
}

#[test]
fn a_different_matrix_with_the_same_determinant_is_not_a_certificate() {
    for input in [DIRECT, RECIP] {
        let source = solve_system(input, &["x", "y"]);
        for mode in [
            "transpose",
            "swap",
            "same_value",
            "label",
            "chain",
            "coordinate",
            "rule",
            "drop",
            "matrix",
        ] {
            let mut s = source.clone();
            let [prep, split] = s.steps.as_mut_slice() else {
                panic!("missing matrix")
            };
            let Some(StepDetail::Calculations(lines)) = &mut prep.detail else {
                panic!("missing work")
            };
            match mode {
                "transpose" => {
                    let Some(Expr::Det(body)) = &mut lines[1].formula else {
                        panic!("missing determinant")
                    };
                    let Expr::Matrix(m) = body.as_mut() else {
                        panic!("missing cells")
                    };
                    assert_ne!(m[0][1], m[1][0]);
                    let [a, b] = m.as_mut_slice() else {
                        panic!("two rows")
                    };
                    std::mem::swap(&mut a[1], &mut b[0]);
                }
                "swap" => lines.swap(1, 2),
                "same_value" => {
                    let value = lines[0].chain.last().unwrap().clone();
                    lines[0].formula = Some(Expr::det(Expr::Matrix(vec![vec![value]])));
                }
                "label" => lines[2].lhs = Some(Expr::sym("Delta_1")),
                "chain" => lines[0].chain[0] = Expr::int(77),
                "coordinate" => prep.args.reverse(),
                "rule" => prep.rule = math_core::RuleId::new("system_augment"),
                "matrix" => {
                    let Expr::Matrix(m) = &mut prep.after else {
                        panic!("matrix")
                    };
                    m[0][2] = Expr::int(73);
                    split.before = prep.after.clone();
                    split.after = prep.after.clone();
                }
                _ => {
                    split.before = prep.before.clone();
                    split.after = prep.before.clone();
                    s.steps.remove(0);
                }
            }
            assert!(!verify(&s).passed(), "{input} {mode}");
        }
    }
}

#[test]
fn reciprocal_zero_and_inconsistent_rows_are_distinct_proofs() {
    const LINE: &str = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=b})}";
    const SINGULAR: &str = "{system({frac({1},{x})=a},{frac({1},{x})+frac({b},{y})=a})}";
    for (input, zero) in [
        (RECIP, true),
        (SINGULAR, true),
        (LINE, false),
        (DIRECT, false),
    ] {
        let mut sol = solve_system(input, &["x", "y"]);
        assert!(verify(&sol).passed());
        let Answer::Conditional { branches } = &mut sol.answer else {
            panic!("missing cases")
        };
        let empty = branches
            .iter_mut()
            .find(|b| matches!(b.answer.as_ref(), Answer::NoSolution { .. }))
            .unwrap();
        let s = &mut empty.steps[0];
        let axis = "system_reciprocal_zero";
        let conflict = "system_parametric_split";
        assert_eq!(
            s.rule.as_str(),
            if zero { axis } else { conflict },
            "{input}"
        );
        s.rule = math_core::RuleId::new(if zero { conflict } else { axis });
        assert!(!verify(&sol).passed(), "{input}");
    }
}

#[test]
fn a_direct_case_cannot_borrow_the_reciprocal_rule_or_vice_versa() {
    for (input, from, to) in [
        (DIRECT, "system_cramer", "system_reciprocal_result"),
        (RECIP, "system_reciprocal_result", "system_cramer"),
        (DIRECT, "system_free_line", "system_reciprocal_line"),
    ] {
        let mut sol = solve_system(input, &["x", "y"]);
        let Answer::Conditional { branches } = &mut sol.answer else {
            panic!("missing cases")
        };
        let leaf = branches
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find(|s| s.rule.as_str() == from)
            .unwrap();
        leaf.rule = math_core::RuleId::new(to);
        assert!(!verify(&sol).passed(), "{input} {from}");
    }
}

#[test]
fn the_rule_examples_identify_the_first_verified_transformation() {
    let rules = math_core::rules::RuleRegistry::builtin_ref().unwrap();
    let cases = &rules.get("system_parametric_split").unwrap().spec().tests;
    for example in &cases.positive {
        let vars = if expr(&example.input)
            .free_symbols()
            .contains(&SymbolId::new("z"))
        {
            &["x", "y", "z"][..]
        } else {
            &["x", "y"][..]
        };
        let sol = solve_system(&example.input, vars);
        assert!(verify(&sol).passed(), "{}", example.input);
        assert_eq!(sol.steps[0].after, expr(&example.expected_after));
    }
}

#[test]
fn a_bare_solution_cannot_pass_as_a_case_of_another_system() {
    let source = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert!(verify(&source).passed());
    for name in [
        "system_reciprocal_zero",
        "system_reciprocal_result",
        "system_free_pair",
        "system_parameter_minors",
    ] {
        let mut bad = source.clone();
        bad.steps[0].rule = math_core::RuleId::new(name);
        assert!(!verify(&bad).passed(), "{name}");
    }
}

#[test]
fn determinant_trace_preserves_constant_denominators_in_original_rows() {
    for d in [2, 3, 5, 7] {
        let input = format!("{{system({{a*x+2*y=2}},{{frac({{a*x}},{{{d}}})-3*y=-1}})}}");
        for options in [Opts::default(), opts(&["x", "y"])] {
            let s = solve(&expr(&input), &options).unwrap();
            assert!(verify(&s).passed(), "{input}");
            let Expr::Matrix(rows) = &s.steps[0].after else {
                panic!("missing matrix")
            };
            let expected = expr(&format!("{{frac({{a}},{{{d}}})}}"));
            assert_eq!(
                MultiPoly::from_expr(&rows[1][0]).unwrap(),
                MultiPoly::from_expr(&expected).unwrap()
            );
            for n in [-2, 0, 1] {
                let b = BTreeMap::from([(SymbolId::new("a"), Rat::from_i64(n))]);
                assert_branch_matches_numeric(
                    matching(branches(&s), &b),
                    &s.problem,
                    &b,
                    &["x", "y"],
                );
            }
        }
    }
}
