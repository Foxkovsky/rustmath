//! Audit regressions for RealOrderProof::Filtered domain preservation and RelOp::Neq.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert::real::{Point, Witness};
use math_core::{
    ast::{
        Answer, BaseSet, Confidence, Domain, Expr, InjectiveKind, MethodId, Obligation, Opts,
        RealOrderProof, RelOp, RuleId, Solution, Step, StepDetail, SymbolId,
    },
    engine::solve_with_report,
    parse_protocol, to_expr,
    verify::verify,
};

fn x() -> SymbolId {
    SymbolId::new("x")
}

fn hole_equation() -> Expr {
    // x = (x - 1) / (x - 1): undefined at x = 1, hence empty solution set.
    let xm1 = Expr::add(vec![Expr::sym("x"), Expr::int(-1)]);
    let rhs = Expr::mul(vec![xm1.clone(), Expr::pow(xm1, Expr::int(-1))]);
    Expr::rel(RelOp::Eq, Expr::sym("x"), rhs)
}

fn zero_power_hole_equation() -> Expr {
    // x = (x - 1)^0: undefined at x = 1.
    let xm1 = Expr::add(vec![Expr::sym("x"), Expr::int(-1)]);
    Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::pow(xm1, Expr::int(0)))
}

fn sign_puncture_equation() -> Expr {
    // x = sign((x - 1)^2): equals 1 for x != 1 and 0 at x = 1.
    let xm1 = Expr::add(vec![Expr::sym("x"), Expr::int(-1)]);
    let sq = Expr::pow(xm1, Expr::int(2));
    Expr::rel(
        RelOp::Eq,
        Expr::sym("x"),
        Expr::func(math_core::ast::FuncKind::Sign, vec![sq]),
    )
}

fn basis_x_minus_1() -> Witness {
    Witness {
        levels: vec![],
        scales: vec![],
        quadratics: vec![],
        power_relations: vec![],
        power_images: vec![],
        basis: vec!["-1".into(), "1".into()],
        points: vec![Point::Rational { value: "1".into() }],
    }
}

fn problem_2_pow_x_eq_2() -> Expr {
    Expr::rel(
        RelOp::Eq,
        Expr::pow(Expr::int(2), Expr::sym("x")),
        Expr::pow(Expr::int(2), Expr::int(1)),
    )
}

fn base_solution(problem: &Expr) -> Solution {
    let (sol, rep) = solve_with_report(problem, &Opts::default()).unwrap();
    assert!(rep.passed());
    sol
}

#[test]
fn filtered_rejects_hole_substitution_between_steps() {
    let problem = problem_2_pow_x_eq_2();
    let honest = Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(1));
    let forged_before = hole_equation();
    let mut sol = base_solution(&problem);
    sol.method = MethodId::ExponentialEqStandard;
    sol.target_vars = vec![x()];
    sol.domain = Domain::real();
    sol.confidence = Confidence::Proved;
    sol.alternatives.clear();
    sol.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    sol.steps = vec![
        Step::transform(
            RuleId::new("exp_eq_same_base"),
            problem,
            honest,
            Obligation::ApplyInjective {
                kind: InjectiveKind::ExpSameBase,
            },
            Confidence::Proved,
            Vec::new(),
        ),
        Step::conclusion(
            RuleId::new("ineq_find_critical_points"),
            forged_before.clone(),
            forged_before,
            Obligation::RealOrder(Box::new(RealOrderProof::Filtered {
                witness: basis_x_minus_1(),
                discarded: Vec::new(),
            })),
            Confidence::Proved,
            Vec::new(),
        ),
    ];
    assert!(
        !verify(&sol).passed(),
        "substituting x = (x-1)/(x-1) between steps must be rejected"
    );
}

#[test]
fn filtered_rejects_hole_substitution_inside_apply_injective() {
    let problem = problem_2_pow_x_eq_2();
    for forged_after in [
        hole_equation(),
        zero_power_hole_equation(),
        sign_puncture_equation(),
    ] {
        let mut sol = base_solution(&problem);
        sol.method = MethodId::ExponentialEqStandard;
        sol.target_vars = vec![x()];
        sol.domain = Domain::real();
        sol.confidence = Confidence::Proved;
        sol.alternatives.clear();
        sol.answer = Answer::NoSolution {
            base_set: BaseSet::Real,
        };
        sol.steps = vec![
            Step::transform(
                RuleId::new("exp_eq_same_base"),
                problem.clone(),
                forged_after.clone(),
                Obligation::ApplyInjective {
                    kind: InjectiveKind::ExpSameBase,
                },
                Confidence::Proved,
                Vec::new(),
            ),
            Step::conclusion(
                RuleId::new("ineq_find_critical_points"),
                forged_after.clone(),
                forged_after,
                Obligation::RealOrder(Box::new(RealOrderProof::Filtered {
                    witness: basis_x_minus_1(),
                    discarded: Vec::new(),
                })),
                Confidence::Proved,
                Vec::new(),
            ),
        ];
        assert!(
            !verify(&sol).passed(),
            "forged ApplyInjective introducing a hidden hole must be rejected"
        );
    }
}

fn harvest_alt_template() -> math_core::ast::AlternativeSolution {
    let quad = to_expr(&parse_protocol("{x^2-5*x+6=0}").unwrap()).unwrap();
    let (quad_sol, _) = solve_with_report(&quad, &Opts::default()).unwrap();
    quad_sol
        .alternatives
        .into_iter()
        .next()
        .expect("quadratic must provide at least one alternative")
}

#[test]
fn filtered_rejects_single_step_forged_alternative() {
    let problem = problem_2_pow_x_eq_2();
    let mut base = base_solution(&problem);
    let forged = hole_equation();
    let mut alt = harvest_alt_template();
    alt.method = MethodId::ExponentialEqStandard;
    alt.target_vars = vec![x()];
    alt.domain = Domain::real();
    alt.confidence = Confidence::Proved;
    alt.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    alt.steps = vec![Step::conclusion(
        RuleId::new("ineq_find_critical_points"),
        forged.clone(),
        forged,
        Obligation::RealOrder(Box::new(RealOrderProof::Filtered {
            witness: basis_x_minus_1(),
            discarded: Vec::new(),
        })),
        Confidence::Proved,
        Vec::new(),
    )];
    base.alternatives = vec![alt];
    assert!(
        !verify(&base).passed(),
        "forged single-step Filtered alternative must fail report.passed()"
    );
}

#[test]
fn filtered_rejects_two_step_forged_alternative() {
    let problem = problem_2_pow_x_eq_2();
    let mut base = base_solution(&problem);
    let forged = hole_equation();
    let mut alt = harvest_alt_template();
    alt.method = MethodId::ExponentialEqStandard;
    alt.target_vars = vec![x()];
    alt.domain = Domain::real();
    alt.confidence = Confidence::Proved;
    alt.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    alt.steps = vec![
        Step::transform(
            RuleId::new("exp_eq_same_base"),
            problem,
            forged.clone(),
            Obligation::ApplyInjective {
                kind: InjectiveKind::ExpSameBase,
            },
            Confidence::Proved,
            Vec::new(),
        ),
        Step::conclusion(
            RuleId::new("ineq_find_critical_points"),
            forged.clone(),
            forged,
            Obligation::RealOrder(Box::new(RealOrderProof::Filtered {
                witness: basis_x_minus_1(),
                discarded: Vec::new(),
            })),
            Confidence::Proved,
            Vec::new(),
        ),
    ];
    base.alternatives = vec![alt];
    assert!(
        !verify(&base).passed(),
        "forged two-step Filtered alternative must fail report.passed()"
    );
}

#[test]
fn neq_real_order_inequalities_solve_and_verify() {
    let cases = [
        ("{root2({x})+root2({x+3})!=3}", "[0, 1) ∪ (1, +inf)"),
        ("{root2({x+1})!=2}", "[-1, 3) ∪ (3, +inf)"),
        ("{abs({x-2})!=3}", "(-inf, -1) ∪ (-1, 5) ∪ (5, +inf)"),
        ("{frac({1},{x-1})!=1}", "(-inf, 1) ∪ (1, 2) ∪ (2, +inf)"),
        ("{root2({x})+abs({x-2})!=4}", "[0, 4) ∪ (4, +inf)"),
        (
            "{frac({root2({x+1})},{x-1})!=1}",
            "[-1, 1) ∪ (1, 3) ∪ (3, +inf)",
        ),
        ("{log({x},{2})!=3}", "(0, 8) ∪ (8, +inf)"),
        ("{root2({x})+1!=0}", "[0, +inf)"),
        ("{root2({x})-root2({x})!=0}", "NoSolution"),
    ];
    for (src, expected) in cases {
        let node = parse_protocol(src).unwrap_or_else(|e| panic!("parse {src}: {e:?}"));
        let expr = to_expr(&node).unwrap_or_else(|e| panic!("convert {src}: {e:?}"));
        let (sol, rep) = solve_with_report(&expr, &Opts::default())
            .unwrap_or_else(|e| panic!("solve {src}: {e:?}"));
        assert!(rep.passed(), "verify failed for {src}: {rep:?}");
        assert_eq!(sol.confidence, Confidence::Proved, "{src}");
        match (&sol.answer, expected) {
            (Answer::NoSolution { .. }, "NoSolution") => {}
            (Answer::IntervalSet { intervals, .. }, exp) => {
                let got = intervals
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" ∪ ");
                assert_eq!(got, exp, "{src}");
            }
            (other, exp) => panic!("{src}: expected {exp}, got {other:?}"),
        }
    }
}

fn assert_real_order_case(src: &str, expected: &str, expect_exp_eq_method: bool) {
    let node = parse_protocol(src).unwrap_or_else(|e| panic!("parse {src}: {e:?}"));
    let expr = to_expr(&node).unwrap_or_else(|e| panic!("convert {src}: {e:?}"));
    let (sol, rep) =
        solve_with_report(&expr, &Opts::default()).unwrap_or_else(|e| panic!("solve {src}: {e:?}"));
    assert!(rep.passed(), "verify failed for {src}: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{src}");
    assert!(
        matches!(
            sol.steps.last().unwrap().obligation,
            Obligation::RealOrder(_)
        ),
        "expected RealOrder for {src}: {:?}",
        sol.steps
    );
    if expect_exp_eq_method {
        assert_eq!(sol.method, math_core::ast::MethodId::ExponentialEqStandard);
    }
    match (&sol.answer, expected) {
        (Answer::NoSolution { .. }, "NoSolution") => {}
        (Answer::IntervalSet { intervals, .. }, exp) => {
            let got = intervals
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ∪ ");
            assert_eq!(got, exp, "{src}");
        }
        (other, exp) => panic!("{src}: expected {exp}, got {other:?}"),
    }
}

#[test]
fn retired_exp_inequalities_and_equations_use_real_order() {
    let cases = [
        ("{-6*2^x+4^x+8<0}", "(1, 2)", false),
        ("{2^(x+2)+4^x-12>0}", "(1, +inf)", false),
        ("{(x^2-1)*3^(2*x)>=0}", "(-inf, -1] ∪ [1, +inf)", false),
        (
            "{4^(3*x^2+x)-8=2*8^(x^2+frac({x},{3}))}",
            "[-1, -1] ∪ [2/3, 2/3]",
            true,
        ),
        ("{4^x-2*2^x+2<0}", "NoSolution", false),
        ("{4^x-4*2^x+4<0}", "NoSolution", false),
        ("{(x^2+1)*2^x<=0}", "NoSolution", false),
        ("{(x-1)^2*2^x<=0}", "[1, 1]", false),
        ("{(x-1)^2*2^x>0}", "(-inf, 1) ∪ (1, +inf)", false),
        ("{2^(frac({1},{x}))>=1}", "(0, +inf)", false),
        ("{(frac({1},{2}))^(frac({1},{x}))<=1}", "(0, +inf)", false),
        (
            "{2^(frac({1},{x}))*3^(frac({1},{x}))>1}",
            "(0, +inf)",
            false,
        ),
        (
            "{2^(frac({1},{x}))!=2}",
            "(-inf, 0) ∪ (0, 1) ∪ (1, +inf)",
            false,
        ),
        ("{root2({3})*4^x<=root2({2})*9^x}", "[1/4, +inf)", false),
        (
            "{root2({3})*4^(frac({1},{x}))<=root2({2})*9^(frac({1},{x}))}",
            "(0, 4]",
            false,
        ),
        ("{-root2({3})*4^x<=root2({2})*9^x}", "(-inf, +inf)", false),
    ];
    for (src, expected, expect_exp_eq_method) in cases {
        assert_real_order_case(src, expected, expect_exp_eq_method);
    }
}

#[test]
fn equation_domain_step_verifies_negative_and_fractional_linear_guards() {
    let cases = [
        "{root2({x})+root2({x+5})=frac({10},{root2({x})})}",
        "{root2({1-x})+root2({9-x})=frac({4},{1-x})}",
        "{root2({frac({1},{2})*x-frac({1},{2})})+root2({-frac({2},{3})*x+6})=frac({3},{root2({frac({1},{2})*x-frac({1},{2})})})}",
        "{root2({-x})+root2({3-x})=frac({3},{-x})}",
    ];
    for src in cases {
        let node = parse_protocol(src).unwrap_or_else(|e| panic!("parse {src}: {e:?}"));
        let expr = to_expr(&node).unwrap_or_else(|e| panic!("convert {src}: {e:?}"));
        let (sol, rep) = solve_with_report(&expr, &Opts::default())
            .unwrap_or_else(|e| panic!("solve {src}: {e:?}"));
        assert!(rep.passed(), "verify failed for {src}: {rep:?}");
        assert_eq!(sol.confidence, Confidence::Proved, "{src}");
        assert_eq!(sol.steps.len(), 2, "expected domain + partition for {src}");
        assert_eq!(sol.steps[0].rule.as_str(), "kernel_collect_domain", "{src}");
        assert!(
            matches!(sol.steps[0].detail, Some(StepDetail::DomainGuards(ref gs)) if !gs.is_empty()),
            "expected DomainGuards for {src}: {:?}",
            sol.steps[0].detail
        );
        assert!(
            matches!(sol.steps[1].obligation, Obligation::RealOrder(_)),
            "expected RealOrder for {src}"
        );
    }
    // Filtered RealOrder chain over an inner radical equation must not regress to sound_only.
    let filtered_src = "{frac({1},{2})*log({-x-16},{3})-log({root2({-x})-4},{3})=1}";
    let node = parse_protocol(filtered_src).unwrap();
    let expr = to_expr(&node).unwrap();
    let (sol, rep) = solve_with_report(&expr, &Opts::default()).unwrap();
    assert!(rep.passed(), "verify failed: {rep:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert!(matches!(
        sol.steps.last().unwrap().obligation,
        Obligation::RealOrder(_)
    ));
}

#[test]
fn retired_exp_subst_and_rational_sqrt_edge_cases_verify_via_real_order() {
    let cases = [
        // Retired ineq_exp_subst cases: rational u(x) with poles, sqrt(P), 0<B<1, mult roots, recip diff.
        (
            "{4^(frac({1},{x}))-3*2^(frac({1},{x}))+2>=0}",
            "(-inf, 0) ∪ (0, 1]",
        ),
        (
            "{4^(root2({x^2-1}))-5*2^(root2({x^2-1}))+4<=0}",
            "[-sqrt(5), -1] ∪ [1, sqrt(5)]",
        ),
        (
            "{frac({1},{4})^x-3*frac({1},{2})^x+2>=0}",
            "(-inf, -1] ∪ [0, +inf)",
        ),
        ("{(2^x-2)^2*(2^x-4)>=0}", "[1, 1] ∪ [2, +inf)"),
        ("{frac({1},{2^x-1})-frac({1},{2^x-2})>=0}", "(0, 1)"),
        ("{2^(x+1)+2^(-x)-3>=0}", "(-inf, -1] ∪ [0, +inf)"),
        (
            "{4^(frac({1},{x}))+2^(frac({1},{x}))+1>0}",
            "(-inf, 0) ∪ (0, +inf)",
        ),
        // Retired solve_rational_sqrt cases: isolated Q=0, 0/0 hole, sqrt((x-2)^2), !=, deg>=3, sqrt(Q)/P.
        ("{(x-5)*root2({x-2})>=0}", "[2, 2] ∪ [5, +inf)"),
        ("{frac({x-2},{root2({x-2})})>0}", "(2, +inf)"),
        ("{frac({x-2},{root2({x-2})})>=0}", "(2, +inf)"),
        ("{frac({root2({x-2})},{x-5})>=0}", "[2, 2] ∪ (5, +inf)"),
        ("{frac({root2({x-2})},{x-2})>=0}", "(2, +inf)"),
        ("{frac({x-1},{x-3})*root2({x-2})>=0}", "[2, 2] ∪ (3, +inf)"),
        ("{(x-5)*root2({(x-2)^2})>=0}", "[2, 2] ∪ [5, +inf)"),
        ("{(x-5)*root2({-(x-2)^2})>=0}", "[2, 2]"),
        ("{(x-1)*root2({x-2})!=0}", "(2, +inf)"),
        (
            "{(x-3)*root2({x^3-x})>=0}",
            "[-1, -1] ∪ [0, 0] ∪ [1, 1] ∪ [3, +inf)",
        ),
    ];
    for (src, expected) in cases {
        assert_real_order_case(src, expected, false);
    }
}

#[test]
fn retired_log_rat_and_sum_cases_verify_via_real_order() {
    let cases = [
        ("{log({frac({x+1},{x-1})},{2})>1}", "(1, 3)"),
        ("{log({x+1},{3})+log({x-1},{3})<=1}", "(1, 2]"),
        (
            "{frac({2},{log({x+1},{2})-log({3},{2})})>-2}",
            "(-1, 1/2) ∪ (2, +inf)",
        ),
        (
            "{frac({x-1},{log10({4*x+1})-log10({5})})>=0}",
            "(-1/4, 1) ∪ (1, +inf)",
        ),
        (
            "{frac({1},{log({x},{2})})<frac({1},{log({x-1},{2})})}",
            "(2, +inf)",
        ),
        ("{(x-3)*log({x-1},{frac({1},{2})})>=0}", "[2, 3]"),
        ("{log({root2({x+1})-1},{2})>=1}", "[8, +inf)"),
        ("{log({abs({x-1})-2},{2})>=1}", "(-inf, -3] ∪ [5, +inf)"),
        ("{root2({x-1})*(log({x},{2})-1)>=0}", "[1, 1] ∪ [2, +inf)"),
    ];
    for (src, expected) in cases {
        assert_real_order_case(src, expected, false);
    }
    // Reviewer check: didactic chart, same-base rational log/ln, fractional level, and system.
    for (src, expected) in [
        (
            "{frac({2},{log({x},{2})-1})>-2}",
            Some("(0, 1) ∪ (2, +inf)"),
        ),
        (
            "{log({frac({x+5},{x-1})},{2})>=log({x+1},{2})}",
            Some("(1, 3]"),
        ),
        ("{ln({frac({x+5},{x-1})})>=ln({x+1})}", Some("(1, 3]")),
        ("{log({frac({x+1},{x-1})},{2})>=frac({1},{2})}", None),
        (
            "{system({>=({frac({x-1},{log10({4*x+1})-log10({5})})},{0})},{<=({x},{3})})}",
            Some("(-1/4, 1) ∪ (1, 3]"),
        ),
    ] {
        let node = parse_protocol(src).unwrap_or_else(|e| panic!("parse {src}: {e:?}"));
        let expr = to_expr(&node).unwrap_or_else(|e| panic!("convert {src}: {e:?}"));
        let (sol, rep) = solve_with_report(&expr, &Opts::default())
            .unwrap_or_else(|e| panic!("solve {src}: {e:?}"));
        assert!(rep.passed(), "verify failed for {src}: {rep:?}");
        assert_eq!(sol.confidence, Confidence::Proved, "{src}");
        if let Some(exp) = expected {
            let Answer::IntervalSet { intervals, .. } = &sol.answer else {
                panic!("{src}: expected IntervalSet, got {:?}", sol.answer);
            };
            let got = intervals
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ∪ ");
            assert_eq!(got, exp, "{src}");
        }
    }
}
