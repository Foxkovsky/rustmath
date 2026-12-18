//! Epic 5 regression tests: De Moivre n-th roots, complex-coefficient equations,
//! modulus equations, complex linear systems, complex matrices, and trig matrix inverses.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, BaseSet, Completeness, Confidence, Expr, Opts, SymbolId,
};
use math_core::{canon, parse_protocol, solve, to_expr_for_solve, verify};

fn parse_expr(input: &str) -> Expr {
    to_expr_for_solve(
        &parse_protocol(input).unwrap_or_else(|err| panic!("parse failed for `{input}`: {err:?}")),
    )
    .unwrap_or_else(|err| panic!("convert failed for `{input}`: {err:?}"))
}

fn canon_expr(input: &str) -> Expr {
    canon(&parse_expr(input)).unwrap()
}

fn solve_complex(input: &str) -> math_core::Solution {
    let expr = parse_expr(input);
    let opts = Opts::new().with_allow_complex(true);
    let solution =
        solve(&expr, &opts).unwrap_or_else(|err| panic!("solve failed for `{input}`: {err:?}"));
    let report = verify(&solution);
    assert!(
        report.passed(),
        "verification failed for `{input}`: {report:?}"
    );
    assert_eq!(
        solution.confidence,
        Confidence::Proved,
        "expected Proved for `{input}`"
    );
    assert!(
        solution.steps.len() >= 2,
        "expected >= 2 steps for `{input}`, got {}",
        solution.steps.len()
    );
    solution
}

fn solve_real(input: &str) -> math_core::Solution {
    let expr = parse_expr(input);
    let solution = solve(&expr, &Opts::new())
        .unwrap_or_else(|err| panic!("solve failed for `{input}`: {err:?}"));
    let report = verify(&solution);
    assert!(
        report.passed(),
        "verification failed for `{input}`: {report:?}"
    );
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.steps.len() >= 2);
    solution
}

#[test]
fn epic5_demoivre_roots_and_powers() {
    let root_cases = [
        (r"{root({3},{-8})}", 3),
        (r"{root({2+1},{-8})}", 3),
        (r"{root({4},{16})}", 4),
        (r"{root2({9})}", 2),
        (r"{root({12},{-1})}", 12),
        (r"{root({6},{\i})}", 6),
        (r"{root({3},{16})}", 3),
        (r"{root2({\i})}", 2usize),
        (r"{root({4},{-1})}", 4),
        (r"{root2({-1+\i root2({3})})}", 2),
        (r"{root({4},{2 root2({3})+2\i})}", 4),
        (r"{root({6},{1+\i root2({3})})}", 6),
    ];
    for (input, expected_count) in root_cases {
        let sol = solve_complex(input);
        assert_eq!(sol.domain.base_set, BaseSet::Complex);
        match sol.answer {
            Answer::RootSet {
                roots,
                completeness,
            } => {
                assert_eq!(completeness, Completeness::Complete, "input={input}");
                assert_eq!(roots.len(), expected_count, "input={input}");
                assert!(roots.iter().all(|r| r.multiplicity == 1), "input={input}");
            }
            other => panic!("expected RootSet for `{input}`, got {other:?}"),
        }
    }

    let polar_expr = parse_expr(r"{root({4},{2 root2({3})+2\i})}");
    let polar_opts = Opts::new()
        .with_allow_complex(true)
        .with_analysis_mode(AnalysisMode::ComplexPolar);
    let polar_sol = solve(&polar_expr, &polar_opts).unwrap();
    assert!(verify(&polar_sol).passed());
    assert_eq!(polar_sol.confidence, Confidence::Proved);
    assert!(matches!(
        polar_sol.answer,
        Answer::RootSet { ref roots, completeness: Completeness::Complete } if roots.len() == 4
    ));

    let power_sol = solve_complex(r"{(1+\i)^8*(1-\i root2({3}))^(-6)}");
    assert_eq!(
        power_sol.answer,
        Answer::Expr(parse_expr("{frac({1},{4})}"))
    );
}

#[test]
fn complex_root_degree_limit_never_falls_back_to_one_real_value() {
    let opts = Opts::new().with_allow_complex(true);
    for input in ["{root({13},{1})}", "{root({7+6},{-1})}", "{root({13},{0})}"] {
        let expr = parse_expr(input);
        assert!(solve(&expr, &opts).is_err(), "{input}");
        assert!(matches!(solve_real(input).answer, Answer::Expr(_)));
    }
}

#[test]
fn epic5_complex_coeff_equations_and_trinomials() {
    let cases = [
        (r"{z^2+(5-2\i) z+5(1-\i)=0}", 2usize),
        (r"{z^2+(2\i-3) z+5-\i=0}", 2),
        (r"{(z+1)^4+16=0}", 4),
        (r"{z^4-(1+\i) z^2+2(1+\i)=0}", 4),
        (r"{z^6+4z^3+3=0}", 6),
        (r"{z^8+15z^4-16=0}", 8),
    ];
    for (input, expected_roots) in cases {
        let sol = solve_complex(input);
        assert_eq!(sol.domain.base_set, BaseSet::Complex);
        match sol.answer {
            Answer::RootSet {
                roots,
                completeness,
            } => {
                assert_eq!(completeness, Completeness::Complete, "input={input}");
                assert_eq!(roots.len(), expected_roots, "input={input}");
            }
            other => panic!("expected RootSet for `{input}`, got {other:?}"),
        }
    }
}

#[test]
fn epic5_modulus_equations_and_infeasible_no_solution() {
    let sol1 = solve_complex(r"{abs({z})-z=1+2\i}");
    match sol1.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(completeness, Completeness::Complete);
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, canon_expr(r"{frac({3},{2})-2\i}"));
        }
        other => panic!("unexpected answer: {other:?}"),
    }

    let sol2 = solve_complex(r"{abs({z})+z=2+\i}");
    match sol2.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(completeness, Completeness::Complete);
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, parse_expr(r"{frac({3},{4})+\i}"));
        }
        other => panic!("unexpected answer: {other:?}"),
    }

    let infeasible = solve_complex(r"{abs({z})-z=-1+2\i}");
    assert_eq!(
        infeasible.answer,
        Answer::NoSolution {
            base_set: BaseSet::Complex,
        }
    );
}

#[test]
fn epic5_complex_linear_systems_and_soundness_isolation() {
    let sys2 = solve_complex(
        r"{system({=({(3-\i) z_1+(4+2\i) z_2},{1+3\i})},{=({(4+2\i) z_1-(2+3\i) z_2},{7})})}",
    );
    match sys2.answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness,
        } => {
            assert_eq!(completeness, Completeness::Complete);
            assert!(free_vars.is_empty());
            assert_eq!(assignments.get(&SymbolId::new("z_1")), Some(&Expr::int(1)));
            assert_eq!(
                assignments.get(&SymbolId::new("z_2")),
                Some(&parse_expr(r"{\i}"))
            );
        }
        other => panic!("expected SystemSolution, got {other:?}"),
    }

    let sys3 = solve_complex(
        r"{system({=({z_1+\i z_2+z_3},{2+\i})},{=({(1-\i) z_1+z_2-z_3},{1-2\i})},{=({z_1-z_2+\i z_3},{1})})}",
    );
    match sys3.answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness,
        } => {
            assert_eq!(completeness, Completeness::Complete);
            assert!(free_vars.is_empty());
            assert_eq!(assignments.get(&SymbolId::new("z_1")), Some(&Expr::int(2)));
            assert_eq!(
                assignments.get(&SymbolId::new("z_2")),
                Some(&parse_expr(r"{\i}"))
            );
            assert_eq!(
                assignments.get(&SymbolId::new("z_3")),
                Some(&parse_expr(r"{1+\i}"))
            );
        }
        other => panic!("expected 3x3 SystemSolution, got {other:?}"),
    }

    let inconsistent = solve_complex(
        r"{system({=({(1+\i) z_1+(2-\i) z_2},{3})},{=({(2+2\i) z_1+(4-2\i) z_2},{5})})}",
    );
    assert_eq!(
        inconsistent.answer,
        Answer::NoSolution {
            base_set: BaseSet::Complex,
        }
    );

    // Underdetermined two-unknown single complex equation MUST fail closed under BaseSet::Complex.
    let underdetermined = parse_expr(r"{(1+\i) x+(-2+5\i) y=-4+17\i}");
    assert!(solve(&underdetermined, &Opts::new().with_allow_complex(true)).is_err());

    // Complex equations MUST fail closed under BaseSet::Real.
    let quad_complex = parse_expr(r"{z^2+(5-2\i) z+5(1-\i)=0}");
    assert!(solve(&quad_complex, &Opts::new()).is_err());
}

#[test]
fn epic5_complex_matrix_and_symbolic_trig_inverse() {
    let mat_sol = solve_complex(
        r"{(1+\i) mat({mat_row({1},{\i})},{mat_row({1},{-\i})})+(1-\i) mat({mat_row({\i},{1})},{mat_row({-\i},{1})})}",
    );
    let expected_mat = canon_expr(r"{mat({mat_row({2+2\i},{0})},{mat_row({0},{2-2\i})})}");
    assert_eq!(mat_sol.answer, Answer::Expr(expected_mat));

    let rot_sol = solve_real(
        r"{(mat({mat_row({cos({α})},{-sin({α})})},{mat_row({sin({α})},{cos({α})})}))^(-1)}",
    );
    let expected_rot =
        parse_expr(r"{mat({mat_row({cos({α})},{sin({α})})},{mat_row({-sin({α})},{cos({α})})})}");
    assert_eq!(rot_sol.answer, Answer::Expr(expected_rot));
}

#[test]
fn demoivre_setup_proves_modulus_and_principal_argument() {
    for (index, wrong) in [
        (0, Expr::int(2)),
        (1, Expr::int(0)),
        (1, parse_expr(r"{-\pi}")),
    ] {
        let mut sol = solve_complex(r"{root({4},{-1})}");
        let Some(math_core::ast::StepDetail::Calculations(lines)) = &mut sol.steps[0].detail else {
            panic!("missing polar setup");
        };
        lines[index].chain[0] = wrong;
        assert!(!verify(&sol).passed());
    }
    for (input, value) in [("{root({3},{-8})}", -2), ("{root({4},{16})}", 2)] {
        let sol = solve(&parse_expr(input), &Opts::new()).unwrap();
        assert_eq!(sol.domain.base_set, BaseSet::Real);
        assert_eq!(sol.answer, Answer::Expr(Expr::int(value)));
    }
}
