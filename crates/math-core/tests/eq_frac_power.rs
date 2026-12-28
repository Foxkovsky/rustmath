//! End-to-end verification of fractional-power equations `a * P(x)^(m/n) + c = 0` (`m >= 2`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, BaseSet, Confidence, Expr, FuncKind, Opts};
use math_core::{parse_protocol, solve, to_expr, verify};

fn sqrt(e: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![e])
}

fn solve_roots(input: &str) -> Vec<Expr> {
    let parsed = parse_protocol(input).unwrap();
    let sol = solve(&to_expr(&parsed).unwrap(), &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    match sol.answer {
        Answer::RootSet { roots, .. } => {
            let mut out: Vec<Expr> = roots.into_iter().map(|r| r.expr).collect();
            out.sort();
            out
        }
        other => panic!("{input}: expected RootSet, got {other:?}"),
    }
}

fn assert_roots(input: &str, expected: Vec<Expr>) {
    let mut exp = expected;
    exp.sort();
    assert_eq!(solve_roots(input), exp, "{input}");
}

#[test]
fn quadratic_and_higher_power_fractional_exponent_equations_verify() {
    // x^(2/5) = 2  =>  x = +-4*sqrt(2)
    assert_roots(
        "{x^(frac({2},{5}))=2}",
        vec![
            Expr::mul(vec![Expr::int(-4), sqrt(Expr::int(2))]),
            Expr::mul(vec![Expr::int(4), sqrt(Expr::int(2))]),
        ],
    );

    // (2x - 1)^(2/3) = 3  =>  x = 1/2 +- (3/2)*sqrt(3)
    let p_root = Expr::add(vec![
        Expr::rat(1, 2),
        Expr::mul(vec![Expr::rat(3, 2), sqrt(Expr::int(3))]),
    ]);
    let m_root = Expr::add(vec![
        Expr::rat(1, 2),
        Expr::mul(vec![Expr::rat(-3, 2), sqrt(Expr::int(3))]),
    ]);
    assert_roots("{(2*x-1)^(frac({2},{3}))=3}", vec![p_root, m_root]);

    // (3 - 2x^3)^(2/3) = 9  =>  x = -root(3, 12), x = root(3, 15)
    assert_roots(
        "{(3-2*x^3)^(frac({2},{3}))=9}",
        vec![
            Expr::mul(vec![Expr::int(-1), Expr::root(Expr::int(3), Expr::int(12))]),
            Expr::root(Expr::int(3), Expr::int(15)),
        ],
    );

    // x^(3/2) = 8  =>  x = 4 (even denom domain x >= 0)
    assert_roots("{x^(frac({3},{2}))=8}", vec![Expr::int(4)]);

    // (x - 1)^(3/4) = 8  =>  x = 17
    assert_roots("{(x-1)^(frac({3},{4}))=8}", vec![Expr::int(17)]);

    // (x^2 - 1)^(2/3) = 4  =>  (x^2 - 1)^2 = 64 => x^2 = 9 (t = -7 rejected) => x = +-3
    assert_roots(
        "{(x^2-1)^(frac({2},{3}))=4}",
        vec![Expr::int(-3), Expr::int(3)],
    );
}

#[test]
fn fractional_power_no_solution_and_forged_root_rejection() {
    // (2 - 3x)^(4/7) = -1  =>  NoSolution
    let parsed = parse_protocol("{(2-3*x)^(frac({4},{7}))=-1}").unwrap();
    let sol = solve(&to_expr(&parsed).unwrap(), &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert_eq!(
        sol.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );

    // Adversarial: dropping one of the two roots on x^(2/5) = 2 must fail verify()
    let parsed2 = parse_protocol("{x^(frac({2},{5}))=2}").unwrap();
    let mut forged = solve(&to_expr(&parsed2).unwrap(), &Opts::default()).unwrap();
    if let Answer::RootSet { ref mut roots, .. } = forged.answer {
        roots.pop();
    }
    assert!(
        !verify(&forged).passed(),
        "incomplete root set for x^(2/5) = 2 must be rejected"
    );
}

#[test]
fn signed_reduced_powers_have_no_polynomial_degree_cap_on_the_exponent() {
    assert_roots(
        "{(2*x+3)^(frac({7},{20}))=128}",
        vec![Expr::rat(1048573, 2)],
    );
    assert_roots(
        "{(x+3)^(frac({-11},{2}))=frac({1},{2048})}",
        vec![Expr::int(1)],
    );
    assert_roots(
        "{(1-x)^(frac({-7},{5}))=frac({-1},{128})}",
        vec![Expr::int(33)],
    );
    assert_roots(
        "{(2*x-1)^(frac({10},{3}))=32}",
        vec![
            Expr::add(vec![Expr::rat(1, 2), sqrt(Expr::int(2))]),
            Expr::add(vec![
                Expr::rat(1, 2),
                Expr::mul(vec![Expr::int(-1), sqrt(Expr::int(2))]),
            ]),
        ],
    );
    assert_roots("{(2*x+3)^(frac({101},{103}))=-1}", vec![Expr::int(-2)]);
}

#[test]
fn a_quadratic_base_can_have_four_preimages_or_a_double_root() {
    let rt = sqrt(Expr::int(2));
    let neg = Expr::mul(vec![Expr::int(-1), rt.clone()]);
    assert_roots(
        "{(x^2+2*x-2)^(frac({2},{3}))=2}",
        vec![
            rt.clone(),
            neg.clone(),
            Expr::add(vec![Expr::int(-2), rt]),
            Expr::add(vec![Expr::int(-2), neg]),
        ],
    );
    assert_roots("{(x^2-6*x+9)^(frac({13},{4}))=0}", vec![Expr::int(3)]);
    assert_roots(
        "{(x^2+2*x-4)^(frac({-14},{3}))=1}",
        vec![
            Expr::int(1),
            Expr::int(-3),
            Expr::add(vec![Expr::int(-1), sqrt(Expr::int(6))]),
            Expr::add(vec![
                Expr::int(-1),
                Expr::mul(vec![Expr::int(-1), sqrt(Expr::int(6))]),
            ]),
        ],
    );
}

#[test]
fn emptiness_needs_a_range_or_preimage_proof() {
    for input in [
        "{(1-x)^(frac({-13},{2}))=-1}",
        "{(x+3)^(frac({-7},{5}))=0}",
        "{(x^2+5)^(frac({10},{3}))=32}",
        "{(x^2+5)^(frac({13},{2}))=8192}",
    ] {
        let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
        let sol = solve(&problem, &Opts::default()).unwrap_or_else(|e| panic!("{input}: {e:?}"));
        assert_eq!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            },
            "{input}"
        );
        assert_eq!(sol.confidence, Confidence::Proved, "{input}");
        assert!(verify(&sol).passed(), "{input}");
    }
    let input = "{(x+3)^(frac({4},{3}))=2}";
    let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
    if let Ok(sol) = solve(&problem, &Opts::default()) {
        assert!(!matches!(sol.answer, Answer::NoSolution { .. }));
    }
}

#[test]
fn compressed_power_replay_binds_both_branches_and_original_domain() {
    let input = "{(x+1)^(frac({-10},{3}))=frac({1},{32})}";
    let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let sol = solve(&problem, &Opts::default()).unwrap();
    assert_eq!(sol.confidence, Confidence::Proved);
    assert!(verify(&sol).passed());
    assert!(!sol.domain.constraints.is_empty());
    let mut bad = sol.clone();
    let Answer::RootSet { roots, .. } = &mut bad.answer else {
        panic!("root set")
    };
    assert_eq!(roots.len(), 2);
    roots.pop();
    assert!(!verify(&bad).passed());
    let mut bad = sol.clone();
    bad.domain.constraints.clear();
    assert!(!verify(&bad).passed());
    let mut bad = sol.clone();
    bad.problem =
        to_expr(&parse_protocol("{(x+1)^(frac({-10},{3}))=frac({-1},{32})}").unwrap()).unwrap();
    bad.steps[0].before = bad.problem.clone();
    assert!(!verify(&bad).passed());
}

#[test]
fn negative_exponent_range_argument_is_bound_to_original_guards() {
    use math_core::verify::{VerificationContext, verify_step};
    use math_core::{Constraint, Domain, Obligation, RelOp, RuleId, Step, SymbolId};
    let x = SymbolId::new("x");
    let vars = [x.clone()];
    let answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    for (input, valid) in [
        ("{(x+3)^(frac({-7},{5}))=0}", true),
        ("{(1-x)^(frac({-13},{2}))=-1}", true),
        ("{(1-x)^(frac({-13},{2}))=1}", false),
        ("{(1-x)^(frac({-13},{5}))=-1}", false),
    ] {
        let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
        let Expr::Rel(RelOp::Eq, lhs, _) = &problem else {
            panic!()
        };
        let Expr::Pow(base, _) = lhs.as_ref() else {
            panic!()
        };
        let mut domain = Domain::real();
        domain.insert(Constraint::NonZero(*base.clone()));
        if input.contains("{2}") {
            domain.insert(Constraint::NonNegative(*base.clone()));
        }
        let step = Step::conclusion(
            RuleId::new("kernel_filter_domain_roots"),
            problem.clone(),
            problem.clone(),
            Obligation::NoSolutionProof,
            Confidence::Proved,
            vec![],
        );
        let check = |guards: &Domain| {
            verify_step(
                &VerificationContext::new(&problem, Some(&x), &vars, guards, Some(&answer)),
                &step,
                0,
            )
            .failure
        };
        assert_eq!(
            check(&domain).is_none(),
            valid,
            "{problem:?}, {domain:?}, {:?}",
            check(&domain)
        );
        assert!(check(&Domain::real()).is_some());
    }
}

#[test]
fn reciprocal_of_a_negative_power_does_not_restore_zero() {
    for input in [
        "{frac({1},{(x+2)^(frac({-3},{5}))})=0}",
        "{((x+2)^(frac({-3},{5})))^(-1)=0}",
    ] {
        let problem = to_expr(&parse_protocol(input).unwrap()).unwrap();
        let sol = solve(&problem, &Opts::default()).unwrap();
        assert_eq!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            },
            "{input}"
        );
        assert_eq!(sol.confidence, Confidence::Proved);
        assert!(verify(&sol).passed());
        let mut bad = sol;
        bad.domain.constraints.clear();
        assert!(!verify(&bad).passed());
    }
    assert_roots(
        "{frac({1},{(x+2)^(frac({-3},{5}))})=8}",
        vec![Expr::int(30)],
    );
    assert_roots("{((x+2)^(frac({-3},{5})))^(-1)=8}", vec![Expr::int(30)]);
}

#[test]
fn polynomial_pullback_retains_symbolic_and_exact_branches() {
    assert_roots(
        "{(x^3-x+1)^(frac({5},{3}))=1}",
        vec![Expr::int(-1), Expr::int(0), Expr::int(1)],
    );
    assert_roots(
        "{(x+1)^(frac({2147483647},{2147483646}))=1}",
        vec![Expr::int(0)],
    );
    assert_roots("{root({31},{x+1})=-1}", vec![Expr::int(-2)]);
    let t = sqrt(Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(2), sqrt(Expr::int(2))]),
    ]));
    assert_roots(
        "{(x^2-1)^(frac({2},{3}))=2}",
        vec![t.clone(), Expr::mul(vec![Expr::int(-1), t])],
    );
}
