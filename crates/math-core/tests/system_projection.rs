//! Projection of two equations subject to additional inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{Constraint, StepDetail};
use math_core::{
    Answer, BaseSet, Bound, Confidence, Expr, Interval, MethodId, Obligation, Opts, RuleId,
    Solution, Step, SymbolId, parse_protocol, solve, to_expr_for_solve, verify,
};

fn read(s: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(s).unwrap()).unwrap()
}
fn project(input: &str, var: &str) -> Solution {
    let s = solve(
        &read(input),
        &Opts::new().with_target_var(SymbolId::new(var)),
    )
    .unwrap_or_else(|e| panic!("{input}: {e:?}"));
    assert_eq!(s.confidence, Confidence::Proved);
    assert!(verify(&s).passed());
    assert_eq!(s.target_vars, [SymbolId::new(var)]);
    s
}
const MIXED: &str = "{system({x+y=a},{2x+y=3},{x<0},{y>0})}";

fn segment(var: &str, l: Bound, r: Bound) -> Answer {
    Answer::IntervalSet {
        var: SymbolId::new(var),
        intervals: vec![Interval::new(l, r).unwrap()],
    }
}

#[test]
fn eliminating_variables_is_not_a_certificate_for_an_arbitrary_set() {
    let a = SymbolId::new("a");
    let mut s = project("{a>0}", "a");
    s.problem = read(MIXED);
    s.method = MethodId::InequalitySystem;
    s.steps = vec![Step::transform(
        RuleId::new("kernel_eliminate_variable"),
        s.problem.clone(),
        read("{system({3-a<0},{2a-3>0})}"),
        Obligation::IntervalSignProof,
        Confidence::Proved,
        vec![],
    )];
    s.answer = Answer::IntervalSet {
        var: a,
        intervals: vec![Interval::point(Expr::int(42))],
    };
    assert!(!verify(&s).passed());
    s.method = MethodId::InequalityLinear;
    assert!(!verify(&s).passed());
}

#[test]
fn a_unique_pair_has_to_satisfy_every_inequality() {
    for input in [MIXED, "{system({y>0},{4x+2y=6},{-x-y=-a},{x<0})}"] {
        let s = project(input, "a");
        assert_eq!(
            s.answer,
            segment("a", Bound::open(Expr::int(3)), Bound::pos_inf())
        );
    }
    let one = project("{system({x+y=a},{2x-y=3},{x>y})}", "a");
    assert_eq!(
        one.answer,
        segment("a", Bound::neg_inf(), Bound::open(Expr::int(6)))
    );
}

#[test]
fn axes_and_a_zero_rational_coefficient_are_valid_pivots() {
    let s = project("{system({y=a},{x=1},{y>=x})}", "a");
    assert_eq!(
        s.answer,
        segment("a", Bound::closed(Expr::int(1)), Bound::pos_inf())
    );
    let s = project("{system({u-v=0},{v=k},{u>=-1},{2v<3})}", "k");
    assert_eq!(
        s.answer,
        segment(
            "k",
            Bound::closed(Expr::int(-1)),
            Bound::open(Expr::rat(3, 2))
        )
    );
}

#[test]
fn constant_restrictions_still_have_truth_values_after_projection() {
    let s = project("{system({x+y=a},{x-y=a},{x>y},{y>0})}", "a");
    assert_eq!(
        s.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    let s = project("{system({x+y=a},{x-y=a},{x>=y},{y>=0})}", "a");
    assert_eq!(
        s.answer,
        segment("a", Bound::closed(Expr::int(0)), Bound::pos_inf())
    );
    let s = project("{system({u+v=k},{u-v=k},{v>=0})}", "k");
    assert_eq!(
        s.answer,
        Answer::IntervalSet {
            var: SymbolId::new("k"),
            intervals: vec![Interval::all_reals()]
        }
    );
}

#[test]
fn linear_constraints_on_a_polynomial_right_side_need_all_components() {
    let s = project("{system({x=a^2},{y=a},{x>1},{y<=3})}", "a");
    assert_eq!(
        s.answer,
        Answer::IntervalSet {
            var: SymbolId::new("a"),
            intervals: vec![
                Interval::new(Bound::neg_inf(), Bound::open(Expr::int(-1))).unwrap(),
                Interval::new(Bound::open(Expr::int(1)), Bound::closed(Expr::int(3))).unwrap(),
            ]
        }
    );
}

fn reject(solution: &Solution, mutate: impl FnOnce(&mut Solution)) {
    let mut broken = solution.clone();
    mutate(&mut broken);
    assert!(
        !verify(&broken).passed(),
        "accepted {}",
        broken.steps[0].rule.as_str()
    );
}

#[test]
fn zero_and_variable_coefficients_are_different() {
    let s = project("{system({a*x+y=1},{x=1},{y>0})}", "a");
    assert_eq!(
        s.answer,
        segment("a", Bound::neg_inf(), Bound::open(Expr::int(1)))
    );
    let point = project("{system({x=a},{y=1},{x>=y},{x<=y})}", "a");
    assert_eq!(
        point.answer,
        segment(
            "a",
            Bound::closed(Expr::int(1)),
            Bound::closed(Expr::int(1))
        )
    );
    let empty = project("{system({x=a},{y=1},{x>=y},{x<y})}", "a");
    assert_eq!(
        empty.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
}

#[test]
fn both_steps_are_mandatory_and_every_claim_is_bound_to_the_input() {
    let s = project(MIXED, "a");
    reject(&s, |s| {
        s.steps.pop();
        s.answer = segment("a", Bound::closed(Expr::int(42)), Bound::pos_inf());
    });
    reject(&s, |s| {
        s.steps.remove(0);
    });
    reject(&s, |s| s.method = MethodId::InequalityLinear);
    reject(&s, |s| s.steps[0].args.swap(0, 1));
    reject(&s, |s| s.steps[0].args[1] = read("{y=2a+3}"));
    reject(&s, |s| {
        s.steps[0].args[0] = read("{x=frac({(3-a)*(a-4)},{a-4})}")
    });
    reject(&s, |s| {
        s.domain.insert(Constraint::non_zero(Expr::sym("a")))
    });
    reject(&s, |s| s.target_vars.push(SymbolId::new("x")));
    reject(&s, |s| s.steps[1].detail = None);
    let easier = project("{system({x+y=a},{2x+y=3},{x<0})}", "a");
    assert_eq!(easier.answer, s.answer);
    reject(&s, |s| s.steps[1].detail = easier.steps[1].detail.clone());
    reject(&s, |s| {
        s.steps[0].after = easier.steps[0].after.clone();
        s.steps[1] = easier.steps[1].clone();
    });
}

#[test]
fn singular_and_undefined_coordinates_cannot_certify_existence() {
    let s = project("{system({x=a},{y=1},{x>y})}", "a");
    for problem in [
        "{system({x=a},{2x=2a},{x>y})}",
        "{system({x=a},{x*y=a},{x>y})}",
        "{system({x=a},{y=frac({a-2},{a-2})},{x>y})}",
        "{system({x=a},{y=1},{x>y*(a-2)^0})}",
    ] {
        reject(&s, |s| {
            s.problem = read(problem);
            s.steps[0].before = s.problem.clone();
        });
    }
}

#[test]
fn matching_a_tampered_subproof_is_not_sufficient() {
    let s = project("{system({x=a^2},{y=a},{x<=2})}", "a");
    for other in [
        segment("a", Bound::open(Expr::int(-1)), Bound::closed(Expr::int(1))),
        Answer::IntervalSet {
            var: SymbolId::new("a"),
            intervals: vec![Interval::all_reals()],
        },
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
    ] {
        reject(&s, |s| {
            let StepDetail::SubProof(sub) = s.steps[1].detail.as_mut().unwrap() else {
                panic!()
            };
            sub.answer = other.clone();
            s.answer = other;
        });
    }
    reject(&s, |s| {
        let StepDetail::SubProof(sub) = s.steps[1].detail.as_mut().unwrap() else {
            panic!()
        };
        sub.steps.clear();
    });
}

#[test]
fn a_constant_failure_and_a_tautology_have_opposite_conclusions() {
    let all = project("{system({x=a},{y=0},{y<=0})}", "a");
    let empty = project("{system({x=a},{y=0},{y<0})}", "a");
    for (s, fake) in [(&all, &empty), (&empty, &all)] {
        reject(s, |s| {
            s.steps[1].rule = fake.steps[1].rule.clone();
            s.steps[1].obligation = fake.steps[1].obligation.clone();
            s.answer = fake.answer.clone();
        });
    }
}
