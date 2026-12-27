//! Regression & soundness tests for v4.5 linear systems (underdetermined indexed-unknown
//! RREF) and vector geometry (angle cosine `dot(u,v)/(|u|*|v|)` and unit-vector scaling).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, SymbolId, Unsupported};
use math_core::{Opts, solve_with_report};

fn lin_eq(terms: &[(i64, &str)], rhs: i64) -> Expr {
    let lhs = Expr::add(
        terms
            .iter()
            .map(|&(c, v)| Expr::mul(vec![Expr::int(c), Expr::sym(v)]))
            .collect(),
    );
    Expr::rel(RelOp::Eq, lhs, Expr::int(rhs))
}

fn col_vec(vals: &[i64]) -> Expr {
    Expr::matrix(vals.iter().map(|&v| vec![Expr::int(v)]).collect())
}

#[test]
fn underdetermined_indexed_linear_systems_solve_and_verify_without_hints() {
    // 3x4 inhomogeneous system with 2 free variables (rank 2)
    let sys_3x4 = Expr::system(vec![
        lin_eq(&[(2, "x_1"), (7, "x_2"), (3, "x_3"), (1, "x_4")], 6),
        lin_eq(&[(3, "x_1"), (5, "x_2"), (2, "x_3"), (2, "x_4")], 4),
        lin_eq(&[(9, "x_1"), (4, "x_2"), (1, "x_3"), (7, "x_4")], 2),
    ]);
    let (sol, rep) = solve_with_report(&sys_3x4, &Opts::new()).unwrap();
    assert!(rep.passed(), "{rep:?}");
    let Answer::SystemSolution {
        assignments,
        free_vars,
        completeness,
    } = sol.answer
    else {
        panic!("expected SystemSolution, got {:?}", sol.answer);
    };
    assert_eq!(completeness, Completeness::Complete);
    assert_eq!(assignments.len() + free_vars.len(), 4);
    assert!(!free_vars.is_empty());

    // 2x3 homogeneous system
    let hom_2x3 = Expr::system(vec![
        lin_eq(&[(1, "x_1"), (2, "x_2"), (-1, "x_3")], 0),
        lin_eq(&[(2, "x_1"), (9, "x_2"), (-3, "x_3")], 0),
    ]);
    let (sol_h, rep_h) = solve_with_report(&hom_2x3, &Opts::new()).unwrap();
    assert!(rep_h.passed(), "{rep_h:?}");
    assert!(matches!(
        sol_h.answer,
        Answer::SystemSolution { ref free_vars, .. } if free_vars.len() == 1
    ));

    // 3x4 inconsistent system -> proved NoSolution
    let inc_3x4 = Expr::system(vec![
        lin_eq(
            &[(105, "x_1"), (-175, "x_2"), (-315, "x_3"), (245, "x_4")],
            84,
        ),
        lin_eq(
            &[(90, "x_1"), (-150, "x_2"), (-270, "x_3"), (210, "x_4")],
            72,
        ),
        lin_eq(
            &[(75, "x_1"), (-125, "x_2"), (-225, "x_3"), (175, "x_4")],
            59,
        ),
    ]);
    let (sol_i, rep_i) = solve_with_report(&inc_3x4, &Opts::new()).unwrap();
    assert!(rep_i.passed(), "{rep_i:?}");
    assert_eq!(
        sol_i.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
}

#[test]
fn infer_conventional_unknowns_only_when_the_target_is_unambiguous() {
    let system = |x: &str, y: &str| {
        Expr::system(vec![
            Expr::rel(
                RelOp::Eq,
                Expr::add(vec![
                    Expr::mul(vec![Expr::sym("a"), Expr::sym(x)]),
                    Expr::sym(y),
                ]),
                Expr::int(1),
            ),
            Expr::rel(
                RelOp::Eq,
                Expr::add(vec![
                    Expr::sym(x),
                    Expr::mul(vec![Expr::sym("a"), Expr::sym(y)]),
                ]),
                Expr::int(1),
            ),
        ])
    };
    let sys = system("x", "y");
    let (implicit, report) = solve_with_report(&sys, &Opts::new()).unwrap();
    assert!(report.passed());
    let targets = vec![SymbolId::new("x"), SymbolId::new("y")];
    assert_eq!(implicit.target_vars, targets);
    let (explicit, report) =
        solve_with_report(&sys, &Opts::new().with_system_vars(targets)).unwrap();
    assert!(report.passed());
    assert_eq!(implicit.target_vars, explicit.target_vars);
    let outcomes = |result: Answer| {
        let Answer::Conditional { branches } = result else {
            panic!("expected a parameter split")
        };
        assert_eq!(branches.len(), 3);
        branches
            .into_iter()
            .map(|b| {
                let guards = b
                    .condition
                    .guards()
                    .iter()
                    .map(|g| (g.op(), math_core::canon(g.lhs()).unwrap()))
                    .collect::<std::collections::BTreeSet<_>>();
                (guards, b.answer)
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    assert_eq!(outcomes(implicit.answer), outcomes(explicit.answer));

    let sys = system("u", "v");
    assert_eq!(
        solve_with_report(&sys, &Opts::new()),
        Err(Unsupported::NeedsAssumption {
            reason: "parametric_system_specify_unknowns",
            symbols: vec![SymbolId::new("a"), SymbolId::new("u"), SymbolId::new("v")],
        })
    );
}

#[test]
fn vector_angle_cosine_and_unit_vector_verify_and_zero_norm_fails_closed() {
    let u = col_vec(&[4, -2, -4]);
    let v = col_vec(&[6, -3, 2]);
    let dot_uv = Expr::func(FuncKind::Dot, vec![u.clone(), v.clone()]);
    let norm_u = Expr::func(FuncKind::Abs, vec![u.clone()]);
    let norm_v = Expr::func(FuncKind::Abs, vec![v]);

    // Grouped denominator: dot(u, v) / (|u| * |v|) = 22 / (6 * 7) = 11 / 21
    let cos_grouped = Expr::mul(vec![
        dot_uv.clone(),
        Expr::pow(
            Expr::mul(vec![norm_u.clone(), norm_v.clone()]),
            Expr::int(-1),
        ),
    ]);
    let (sol1, rep1) = solve_with_report(&cos_grouped, &Opts::new()).unwrap();
    assert!(rep1.passed(), "{rep1:?}");
    assert_eq!(sol1.answer, Answer::Expr(Expr::rat(11, 21)));

    // Distributed denominator: dot(u, v) * |u|^(-1) * |v|^(-1) = 11 / 21
    let cos_dist = Expr::mul(vec![
        dot_uv,
        Expr::pow(norm_u.clone(), Expr::int(-1)),
        Expr::pow(norm_v, Expr::int(-1)),
    ]);
    let (sol2, rep2) = solve_with_report(&cos_dist, &Opts::new()).unwrap();
    assert!(rep2.passed(), "{rep2:?}");
    assert_eq!(sol2.answer, Answer::Expr(Expr::rat(11, 21)));

    // Unit vector: u / |u| = [2/3, -1/3, -2/3]^T
    let unit_u = Expr::mul(vec![u.clone(), Expr::pow(norm_u, Expr::int(-1))]);
    let (sol3, rep3) = solve_with_report(&unit_u, &Opts::new()).unwrap();
    assert!(rep3.passed(), "{rep3:?}");
    assert_eq!(
        sol3.answer,
        Answer::Expr(Expr::matrix(vec![
            vec![Expr::rat(2, 3)],
            vec![Expr::rat(-1, 3)],
            vec![Expr::rat(-2, 3)],
        ]))
    );

    // Zero-vector denominator MUST fail closed
    let zero_v = col_vec(&[0, 0, 0]);
    let div_zero = Expr::mul(vec![
        u,
        Expr::pow(Expr::func(FuncKind::Abs, vec![zero_v]), Expr::int(-1)),
    ]);
    assert!(solve_with_report(&div_zero, &Opts::new()).is_err());
}
