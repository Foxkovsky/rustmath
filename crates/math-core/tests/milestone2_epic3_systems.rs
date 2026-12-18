//! Projection, branch coverage and independent certificates for nonlinear systems.
#![allow(clippy::unwrap_used, clippy::panic)]
use math_core::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, Opts, Solution, StepDetail, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

const CASES: [(&str, usize); 8] = [
    ("{system({=({x^4+y^4},{82})},{=({x*y},{3})})}", 4),
    ("{system({=({(x-y)*x*y},{30})},{=({(x+y)*x*y},{120})})}", 1),
    (
        "{system({=({frac({x^2+y^2},{x+y})},{frac({10},{3})})},{=({frac({1},{x})+frac({1},{y})},{frac({3},{4})})})}",
        2,
    ),
    (
        "{system({=({frac({x},{y})+frac({y},{x})},{frac({5},{2})})},{=({x^2-y^2},{3})})}",
        2,
    ),
    (
        "{system({=({2*x-3*abs({y})},{1})},{=({abs({x})+2*y},{4})})}",
        1,
    ),
    ("{system({=({y},{x^2+1})},{=({y},{abs({3*x^2-5})})})}", 4),
    ("{system({=({2^x+2^y},{5})},{=({2^(x+y)},{4})})}", 2),
    ("{system({=({8^x},{10*y})},{=({2^x},{5*y})})}", 1),
];

fn checked(input: &str) -> Solution {
    let expr = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let solution = solve(&expr, &Opts::default()).unwrap_or_else(|e| panic!("{input}: {e:?}"));
    let report = verify(&solution);
    assert_eq!(
        report.overall_confidence(),
        Some(Confidence::Proved),
        "{input} {report:?}"
    );
    assert!(solution.steps.len() >= 2);
    assert!(solution.steps.iter().any(|s| matches!(
        s.detail,
        Some(StepDetail::CaseSplit { .. } | StepDetail::SubProof(_))
    )));
    solution
}

#[test]
fn all_real_tuples_are_proved() {
    for (input, count) in CASES {
        let solution = checked(input);
        let Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } = &solution.answer
        else {
            panic!("{input}")
        };
        assert_eq!(tuples.len(), count);
    }
}

#[test]
fn missing_and_forged_tuples_are_rejected() {
    for (input, _) in CASES {
        let mut solution = checked(input);
        let Answer::SolutionTuples { tuples, .. } = &mut solution.answer else {
            panic!("{input}")
        };
        tuples.pop();
        if let Some(StepDetail::Calculations(lines)) =
            &mut solution.steps.last_mut().unwrap().detail
        {
            lines.truncate(tuples.len() * 2);
        }
        assert!(!verify(&solution).passed(), "{input}");
        solution.answer = Answer::NoSolution {
            base_set: BaseSet::Real,
        };
        assert!(!verify(&solution).passed(), "{input}");
        let mut solution = checked(input);
        let Answer::SolutionTuples { tuples, .. } = &mut solution.answer else {
            panic!("{input}")
        };
        tuples[0].insert(SymbolId::new("x"), Expr::int(42));
        assert!(!verify(&solution).passed(), "{input}");
    }
}

#[test]
fn sign_guards_and_denominator_guards_are_mandatory() {
    for (input, _) in &CASES[2..4] {
        let mut solution = checked(input);
        assert!(solution.domain.constraints.len() >= 2);
        solution.domain.constraints.clear();
        assert!(!verify(&solution).passed());
    }
    for (input, _) in &CASES[4..6] {
        let mut solution = checked(input);
        let Some(StepDetail::CaseSplit { items, .. }) = &mut solution.steps[0].detail else {
            panic!()
        };
        items.swap(0, 1);
        assert!(!verify(&solution).passed());
    }
}

#[test]
fn unrelated_subproof_and_wrong_projection_are_rejected() {
    let mut system = checked(CASES[0].0);
    system.steps[1].detail = checked(CASES[1].0).steps[1].detail.clone();
    assert!(!verify(&system).passed());
    let mut system = checked(CASES[6].0);
    for step in &mut system.steps {
        for expr in [&mut step.before, &mut step.after] {
            if let Expr::System(rows) = expr
                && rows.len() > 2
            {
                rows[0] = rows[1].clone();
            }
        }
    }
    assert!(!verify(&system).passed());
}

#[test]
fn equations_are_parametric_in_coefficients_and_names() {
    for (input, expected) in [
        ("{system({a*b=2},{a^4+b^4=17})}", 4),
        ("{system({(x+y)*x*y=6},{(x-y)*x*y=2})}", 1),
        ("{system({y=x^2},{y=abs({2*x^2})})}", 1),
        ("{system({3^x+3^y=10},{3^(x+y)=9})}", 2),
        ("{system({27^x=15*y},{3^x=5*y})}", 1),
    ] {
        let solution = checked(input);
        let Answer::SolutionTuples { tuples, .. } = solution.answer else {
            panic!()
        };
        assert_eq!(tuples.len(), expected, "{input}");
    }
}

#[test]
fn positive_exponential_substitution_does_not_keep_zero_or_negative_roots() {
    let solution = checked(CASES[7].0);
    let Answer::SolutionTuples { tuples, .. } = solution.answer else {
        panic!()
    };
    assert_eq!(tuples[0][&SymbolId::new("x")], Expr::rat(1, 2));
    let radical = Expr::func(math_core::ast::FuncKind::Sqrt, vec![Expr::int(2)]);
    assert_eq!(
        tuples[0][&SymbolId::new("y")],
        Expr::mul(vec![Expr::rat(1, 5), radical])
    );
    let impossible = checked("{system({2^x+2^y=-5},{2^(x+y)=4})}");
    assert!(matches!(
        impossible.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
}

#[test]
fn real_only_steps_respect_the_domain_and_step_budget() {
    for (input, _) in CASES {
        let mut solution = checked(input);
        solution.domain.base_set = BaseSet::Complex;
        assert!(!verify(&solution).passed());
        assert!(solve(&solution.problem, &Opts::default().with_max_steps(1)).is_err());
    }
}

#[test]
fn reduced_polynomial_proof_must_retain_every_root() {
    let mut system = checked(CASES[0].0);
    let Some(StepDetail::SubProof(proof)) = &mut system.steps[1].detail else {
        panic!()
    };
    let Answer::RootSet { roots, .. } = &mut proof.answer else {
        panic!()
    };
    roots.pop();
    assert!(!verify(&system).passed());
}

#[test]
fn missing_targets_cannot_disable_the_projection_certificate() {
    for (input, _) in CASES {
        let mut s = checked(input);
        let Answer::SolutionTuples { tuples, .. } = &mut s.answer else {
            panic!()
        };
        if tuples.len() < 2 {
            continue;
        }
        tuples.pop();
        s.target_vars.clear();
        let mut step = s.steps.remove(0);
        step.after = Expr::rel(math_core::ast::RelOp::Eq, Expr::sym("x"), Expr::int(0));
        step.kind = math_core::ast::StepKind::Transform;
        step.detail = None;
        s.steps = vec![step];
        assert!(!verify(&s).passed(), "{input}");
    }
}

#[test]
fn projected_subproof_cannot_change_its_domain_or_displayed_variable() {
    let mut system = checked(CASES[0].0);
    system.steps[1].args = vec![Expr::sym("y")];
    assert!(!verify(&system).passed());
    let mut system = checked(CASES[0].0);
    let Some(StepDetail::SubProof(proof)) = &mut system.steps[1].detail else {
        panic!()
    };
    proof
        .domain
        .constraints
        .insert(math_core::ast::Constraint::negative(Expr::sym("x")));
    assert!(!verify(&system).passed());
}
