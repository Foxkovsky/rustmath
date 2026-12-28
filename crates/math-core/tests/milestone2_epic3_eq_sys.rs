//! Candidate completeness after changes of coordinate.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, BaseSet, Completeness, Confidence, Constraint, Expr, Obligation, Opts, Solution,
    StepDetail,
};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};
const CASES: &[&str] = &[
    r"{3*root({5},{3*x-1})+2=0}",
    r"{root2({x+1})-root2({9-x})=root2({2*x-12})}",
    r"{root2({3*x+4})+root2({x-4})=2*root2({x})}",
    r"{root2({x^2-1})-frac({6},{root2({x^2-1})})=1}",
    r"{root2({frac({1+x},{x})})+frac({1},{x})=5}",
    r"{frac({4},{root({5},{(11*x-1)^2})})=frac({root({5},{(11*x-1)^2})},{4})}",
    r"{log({log({log({x},{4})},{3})},{2})=0}",
    r"{log({(log({x-4},{2}))^2},{3})=0}",
    r"{(log({4*x},{2}))^2-4*log({x},{4})=12}",
    r"{log({2*x-root2({x+6})},{x+6})=frac({1},{2})}",
    r"{6^((log({x},{6}))^2)+x^(log({x},{6}))=12}",
    r"{z^(log({z},{5}))=25*root({3},{z^4})}",
];
fn proved(text: &str) -> Solution {
    let expr = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let s = solve(&expr, &Opts::new()).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    let report = verify(&s);
    assert!(report.passed(), "{text}: {report:?}");
    assert_eq!(s.confidence, Confidence::Proved, "{text}");
    s
}
fn checked(text: &str) -> Solution {
    let s = proved(text);
    assert!(
        s.steps
            .iter()
            .any(|v| matches!(v.detail, Some(StepDetail::SubProof(_))))
    );
    s
}
#[test]
fn transformed_roots_are_complete() {
    for (text, n) in CASES.iter().zip([1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2]) {
        let mut s = checked(text);
        let Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } = &mut s.answer
        else {
            panic!()
        };
        assert_eq!(roots.len(), n, "{text}");
        roots.pop();
        assert!(!verify(&s).passed(), "{text}");
    }
}
#[test]
fn reject_false_branches_after_squaring() {
    for (i, bad) in [
        (2, Expr::rat(-4, 3)),
        (4, Expr::rat(1, 8)),
        (9, Expr::int(-2)),
    ] {
        let mut s = checked(CASES[i]);
        let Obligation::DomainFilter { discarded } = &s.steps.last().unwrap().obligation else {
            panic!()
        };
        assert!(discarded.contains(&bad));
        let Answer::RootSet { roots, .. } = &mut s.answer else {
            panic!()
        };
        roots[0].expr = bad;
        assert!(!verify(&s).passed());
    }
}
#[test]
fn branch_conditions_and_subproof_anchors_are_checked() {
    for text in &CASES[1..] {
        let mut s = checked(text);
        s.domain.base_set = BaseSet::Complex;
        assert!(!verify(&s).passed());
        s.domain.base_set = BaseSet::Real;
        s.domain.constraints.clear();
        assert!(!verify(&s).passed(), "{text}");
    }
    let mut s = checked(CASES[7]);
    let other = checked(CASES[8]);
    let step = s
        .steps
        .iter_mut()
        .find(|v| matches!(v.detail, Some(StepDetail::SubProof(_))))
        .unwrap();
    step.detail = other
        .steps
        .iter()
        .find(|v| matches!(v.detail, Some(StepDetail::SubProof(_))))
        .unwrap()
        .detail
        .clone();
    assert!(!verify(&s).passed());
}
#[test]
fn changes_of_constants_and_variables() {
    for text in [
        "{2*root({7},{w+1})-4=0}",
        "{log({log({u},{3})},{2})=1}",
        "{root2({z^2-1})-frac({12},{root2({z^2-1})})=1}",
        "{7^((log({x},{7}))^2)+x^(log({x},{7}))=14}",
    ] {
        checked(text);
    }
}

fn has_hole_detail(s: &Solution) -> bool {
    s.steps.iter().any(|step| {
        matches!(
            &step.detail,
            Some(StepDetail::RootChecks(items))
                if items.iter().any(|i| i.verdict == math_core::ast::RootVerdict::DomainViolation)
        ) || matches!(
            &step.detail,
            Some(StepDetail::SignChart { points, .. }) if points.iter().any(|p| p.is_pole)
        )
    })
}

#[test]
fn zeroth_powers_cannot_hide_undefined_points() {
    for (text, root) in [
        ("{root({5},{x+x^0})=1}", None),
        ("{root({2},{(x-1)+((x-1)^0)^0})=1}", None),
        ("{root({5},{x^2-x+x^0})=1}", Some(1)),
        ("{root({5},{x^2-x+((x-1)/(x-1))^0})=1}", Some(0)),
        ("{log({log({x+(x-1)^0},{2})},{3})=0}", None),
        ("{log({log({x+x^0},{2})},{3})=0}", Some(1)),
    ] {
        let s = proved(text);
        if text.contains("root(") {
            assert!(has_hole_detail(&s));
        }
        match (&s.answer, root) {
            (
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                None,
            ) => {}
            (
                Answer::RootSet {
                    roots,
                    completeness: Completeness::Complete,
                },
                Some(n),
            ) => {
                assert_eq!(roots.len(), 1);
                assert_eq!(roots[0].expr, Expr::int(n));
            }
            _ => panic!("{text}: {:?}", s.answer),
        }
        if text.contains("log(") && root.is_none() {
            let mut hidden = s.clone();
            let last = hidden.steps.last_mut().unwrap();
            assert_eq!(last.args, [Expr::int(1)]);
            last.args.clear();
            assert!(!verify(&hidden).passed());
        }
        let mut missing = s.clone();
        let guards = &mut missing.domain.constraints;
        assert!(guards.iter().any(|g| matches!(g, Constraint::NonZero(_))));
        guards.retain(|g| !matches!(g, Constraint::NonZero(_)));
        assert!(!verify(&missing).passed(), "{text}");
        let mut wrong = s;
        wrong.answer = proved("{root({5},{x^2-x+1})=1}").answer;
        assert!(!verify(&wrong).passed(), "{text}");
    }

    let mut s = checked("{root({5},{x+1})=1}");
    s.problem = to_expr_for_solve(&parse_protocol("{root({5},{x+x^0})=1}").unwrap()).unwrap();
    s.steps[0].before = s.problem.clone();
    s.domain
        .constraints
        .insert(Constraint::NonZero(Expr::Symbol(s.target_vars[0].clone())));
    assert!(!verify(&s).passed());
    checked("{root({5},{x+2^0})=1}");
}

#[test]
fn coordinate_proofs_cannot_restrict_the_domain() {
    for text in [CASES[0], CASES[1], CASES[7], CASES[10]] {
        let mut s = checked(text);
        let x = Expr::Symbol(s.target_vars[0].clone());
        s.domain.constraints.insert(Constraint::Zero(x));
        assert!(!verify(&s).passed(), "{text}");
    }
}

#[test]
fn reduced_polynomial_must_be_solved_over_the_reals() {
    let mut s = checked(CASES[7]);
    let step = s
        .steps
        .iter_mut()
        .find(|step| matches!(step.detail, Some(StepDetail::SubProof(_))))
        .unwrap();
    let Some(StepDetail::SubProof(proof)) = &mut step.detail else {
        panic!()
    };
    proof.domain.base_set = BaseSet::Complex;
    assert!(!verify(&s).passed());
}

#[test]
fn displayed_reduction_variable_matches_its_proof() {
    let mut s = checked(CASES[7]);
    let step = s
        .steps
        .iter_mut()
        .find(|step| matches!(step.detail, Some(StepDetail::SubProof(_))))
        .unwrap();
    step.args = vec![Expr::Symbol(s.target_vars[0].clone())];
    assert!(!verify(&s).passed());
}
