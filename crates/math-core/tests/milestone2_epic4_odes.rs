//! ODE regression and mutation checks.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, FuncKind, Obligation, OdeForm,
    Opts, RelOp, Solution, SymbolId,
};
use math_core::{solve, to_expr_for_solve, verify};
const CASES: &[&str] = &[
    r"{derivation_diff({x},{y})=frac({3*y},{x})+x}",
    r"{derivation_diff({x},{y})=\e^(x+y)}",
    r"{x*y+root2({1-x^2})*derivation_diff({x},{y})=0}",
    r"{y*\e^(2*x)-(1+\e^(2*x))*derivation_diff({x},{y})=0}",
    r"{2*\e^x*tan({y})+(1+\e^x)*(sec({y}))^2*derivation_diff({x},{y})=0}",
    r"{system({=({1+y^2-x*y*derivation_diff({x},{y})},{0})},{=({function({y},{1})},{0})})}",
    r"{system({=({(x^2*y-y)+(x*y^2+x)*derivation_diff({x},{y})},{0})},{=({function({y},{1})},{1})})}",
    r"{derivation_diff({x},{y})=cos({x+y})}",
    r"{derivation_diff({x},{y})=(4*x+y+1)^2}",
    r"{derivation_diff({x},{y})=frac({1},{2*x+y})}",
    r"{derivation_diff({x},{y})=frac({x-y},{x+y})}",
    r"{y^2+(x^2-x*y)*derivation_diff({x},{y})=0}",
    r"{x*(derivation_diff({x},{y})+\e^(frac({y},{x})))=y}",
    r"{system({=({derivation_diff({t},{x})},{y-x})},{=({derivation_diff({t},{y})},{y-2*x})},{=({function({x},{0})},{1})},{=({function({y},{0})},{1})})}",
    r"{system({=({derivation_diff({t},{x})},{2*x-5*y})},{=({derivation_diff({t},{y})},{5*x-6*y})})}",
    r"{system({=({derivation_diff({t},{x})},{3*x-2*y})},{=({derivation_diff({t},{y})},{4*x+7*y})},{=({function({x},{0})},{1})},{=({function({y},{0})},{0})})}",
    r"{system({=({derivation_diff({t},{x})},{-x+2*y})},{=({derivation_diff({t},{y})},{-2*x-5*y})},{=({function({x},{0})},{0})},{=({function({y},{0})},{1})})}",
];

fn solve_protocol(text: &str) -> Solution {
    let expr = to_expr_for_solve(&math_core::parse_protocol(text).unwrap()).unwrap();
    let s = solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    let report = verify(&s);
    assert!(report.passed(), "{text}: {report:?}");
    assert_eq!(s.confidence, Confidence::Proved);
    assert!(s.steps.len() >= 2, "{text}");
    assert!(s.steps.iter().all(|step| {
        step.before != step.after
            || matches!(
                step.obligation,
                Obligation::OdeCheck {
                    form: OdeForm::Explicit
                }
            )
    }));
    s
}

#[test]
fn integrating_factor_excludes_origin() {
    let s = solve_protocol(CASES[0]);
    assert!(
        s.domain
            .constraints
            .contains(&Constraint::NonZero(Expr::sym("x")))
    );
    assert!(matches!(s.answer,Answer::Ode(ref value) if value.form==OdeForm::Explicit));
}

#[test]
fn separated_and_substituted_first_integrals() {
    for text in CASES[1..5].iter().chain(&CASES[6..13]).chain(&[
        r"{derivation_diff({u},{v})=\e^(2*u-3*v)}",
        r"{derivation_diff({x},{y})=(9*x+y-5)^2}",
        r"{derivation_diff({t},{z})=frac({1},{3*t+2*z+4})}",
        r"{derivation_diff({s},{w})=cos({2*s+2*w-3})}",
        r"{derivation_diff({x},{y})=frac({2*x-y},{x+y})}",
    ]) {
        let s = solve_protocol(text);
        let Answer::Ode(value) = &s.answer else {
            panic!("{text}")
        };
        assert_eq!(value.completeness, Completeness::SoundOnly);
        assert!(matches!(
            s.steps.last().unwrap().obligation,
            Obligation::OdeCheck {
                form: OdeForm::Implicit | OdeForm::Explicit
            }
        ));
        assert_eq!(
            value.constants.is_empty(),
            matches!(s.problem, Expr::System(_))
        );
    }
}

#[test]
fn systems_include_spectral_data_and_verified_initial_values() {
    for text in CASES[13..].iter().chain(&[
        r"{system({=({derivation_diff({t},{x})},{3*x+4*y})},{=({derivation_diff({t},{y})},{-x-y})})}",
        r"{system({=({derivation_diff({t},{x})},{2*x})},{=({derivation_diff({t},{y})},{-2*x+2*y})})}",
    ]){
        let s=solve_protocol(text);
        let Answer::SystemSolution{free_vars,..}=&s.answer else{panic!("{text}")};
        assert_eq!(s.steps.len(),if free_vars.is_empty(){4}else{3});
        assert_eq!(s.steps[0].rule.as_str(),"matrix_eigen_charpoly");
        assert_eq!(s.steps[1].rule.as_str(),"matrix_eigen_eval");
        assert_eq!(s.steps[2].rule.as_str(),"ode_system_2x2");
        assert_eq!(s.steps.last().unwrap().obligation,Obligation::OdeSystemCheck);
    }
}

#[test]
fn incompatible_initial_slope_forces_contradiction() {
    let mut s = solve_protocol(CASES[5]);
    assert_eq!(
        s.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    assert_eq!(
        s.steps.last().unwrap().obligation,
        Obligation::NoSolutionProof
    );
    let Expr::System(rows) = &mut s.problem else {
        panic!()
    };
    let Expr::Rel(_, _, value) = &mut rows[1] else {
        panic!()
    };
    **value = Expr::int(1);
    s.steps[0].before = s.problem.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn implicit_verification_checks_partials_and_initial_value() {
    for (case, wrong_term) in [(1, Expr::sym("x")), (6, Expr::int(1)), (12, Expr::sym("y"))] {
        let mut s = solve_protocol(CASES[case]);
        let Answer::Ode(value) = &mut s.answer else {
            panic!()
        };
        let Expr::Rel(_, _, rhs) = &mut value.relation else {
            panic!()
        };
        **rhs = Expr::add(vec![(**rhs).clone(), wrong_term]);
        s.steps.last_mut().unwrap().after = value.relation.clone();
        assert!(!verify(&s).passed());
    }
}

#[test]
fn reduction_requires_denominator_and_rejects_complex_domain() {
    let mut s = solve_protocol(CASES[2]);
    s.domain.constraints.clear();
    assert!(!verify(&s).passed());
    let mut s = solve_protocol(CASES[8]);
    s.domain.base_set = BaseSet::Complex;
    assert!(!verify(&s).passed());
}

#[test]
fn spectral_data_must_match_the_original_matrix() {
    let mut s = solve_protocol(CASES[16]);
    let Expr::System(rows) = &mut s.steps[1].after else {
        panic!()
    };
    let Expr::Rel(_, _, value) = &mut rows[3] else {
        panic!()
    };
    **value = Expr::matrix(vec![vec![Expr::int(0)], vec![Expr::int(-1)]]);
    s.steps[2].before = s.steps[1].after.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn rank_one_family_is_not_a_general_solution() {
    let mut s = solve_protocol(
        r"{system({=({derivation_diff({t},{x})},{y})},{=({derivation_diff({t},{y})},{-x})})}",
    );
    let Answer::SystemSolution { assignments, .. } = &mut s.answer else {
        panic!()
    };
    let candidate = |sign, k| {
        Expr::mul(vec![
            Expr::int(sign),
            Expr::add(vec![Expr::sym("C1"), Expr::sym("C2")]),
            Expr::func(k, vec![Expr::sym("t")]),
        ])
    };
    assignments.insert(SymbolId::new("x"), candidate(1, FuncKind::Cos));
    assignments.insert(SymbolId::new("y"), candidate(-1, FuncKind::Sin));
    s.steps.last_mut().unwrap().after = Expr::system(
        assignments
            .iter()
            .map(|(name, val)| Expr::rel(RelOp::Eq, Expr::Symbol(name.clone()), val.clone()))
            .collect(),
    );
    assert!(!verify(&s).passed());
}

#[test]
fn explicit_family_requires_guard() {
    let mut unguarded = solve_protocol(CASES[0]);
    unguarded.domain.constraints.clear();
    assert!(!verify(&unguarded).passed());
}

fn reject_modified_relation(case: usize, modify: impl FnOnce(&mut Expr, &mut Expr)) {
    let mut s = solve_protocol(CASES[case]);
    let Answer::Ode(value) = &mut s.answer else {
        panic!()
    };
    let Expr::Rel(_, lhs, rhs) = &mut value.relation else {
        panic!()
    };
    modify(lhs, rhs);
    s.steps.last_mut().unwrap().after = value.relation.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn complete_family_needs_an_unrestricted_constant() {
    for coefficient in [Expr::int(0), Expr::pow(Expr::sym("C1"), Expr::int(2))] {
        reject_modified_relation(0, |_, rhs| {
            *rhs = Expr::add(vec![
                Expr::mul(vec![coefficient, Expr::pow(Expr::sym("x"), Expr::int(3))]),
                Expr::mul(vec![Expr::int(-1), Expr::pow(Expr::sym("x"), Expr::int(2))]),
            ]);
        });
    }
}

#[test]
fn implicit_relation_requires_declared_constant() {
    reject_modified_relation(1, |_, rhs| *rhs = Expr::int(0));
}

#[test]
fn implicit_ivp_excludes_undefined_offsets() {
    reject_modified_relation(6, |lhs, rhs| {
        for side in [lhs, rhs] {
            *side = Expr::add(vec![side.clone(), Expr::ln(Expr::int(-1))]);
        }
    });
}

#[test]
fn implicit_ivp_requires_initial_point_in_domain() {
    let mut s = solve_protocol(CASES[6]);
    s.domain.insert(Constraint::NonZero(Expr::add(vec![
        Expr::sym("x"),
        Expr::int(-1),
    ])));
    assert!(!verify(&s).passed());
}

#[test]
fn implicit_real_family_rejects_imaginary_offsets() {
    reject_modified_relation(1, |_, rhs| {
        *rhs = Expr::add(vec![
            rhs.clone(),
            Expr::constant(math_core::ast::MathConst::I),
        ]);
    });
}

#[test]
fn homogeneous_reduction_requires_leading_coefficient_guard() {
    let mut s = solve_protocol(CASES[11]);
    let initial = s.domain.constraints.len();
    s.domain
        .constraints
        .retain(|constraint| !matches!(constraint, Constraint::NonZero(Expr::Add(_))));
    assert_eq!(s.domain.constraints.len() + 1, initial);
    assert!(!verify(&s).passed());
}

#[test]
fn explicit_answer_requires_the_correct_function_and_argument() {
    for (order, arg) in [(0, Expr::int(0)), (1, Expr::sym("x")), (1, Expr::int(0))] {
        reject_modified_relation(0, |lhs, _| {
            *lhs = Expr::func_call(SymbolId::new("y"), order, vec![arg])
        });
    }
}

#[test]
fn reduction_cannot_multiply_by_an_unguarded_zero() {
    let mut s = solve_protocol(CASES[1]);
    let Expr::Rel(_, lhs, rhs) = &mut s.steps[0].after else {
        panic!()
    };
    for side in [lhs, rhs] {
        **side = Expr::mul(vec![Expr::sym("y"), (**side).clone()]);
    }
    s.steps[1].before = s.steps[0].after.clone();
    assert!(!verify(&s).passed());
}

#[test]
fn the_diagonal_system_declares_only_its_two_integration_constants() {
    let mut sol = solve_protocol(
        "{system({=({derivation_diff({t},{x})},{2*x})},{=({derivation_diff({t},{y})},{3*y})})}",
    );
    let Answer::SystemSolution { free_vars, .. } = &mut sol.answer else {
        panic!("system")
    };
    assert_eq!(
        free_vars.as_slice(),
        [SymbolId::new("C1"), SymbolId::new("C2")]
    );
    free_vars.push(SymbolId::new("extra"));
    assert!(!verify(&sol).passed());
}
