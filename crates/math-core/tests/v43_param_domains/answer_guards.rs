//! Claimed values must be defined everywhere on the branch that emits them.
use super::expr;
use math_core::{
    Answer, Bound, Constraint, Expr, Interval, Opts, RelOp, Solution, SymbolId, solve_with_report,
    verify,
};

fn checked(problem: &str) -> Solution {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (sol, report) = solve_with_report(&expr(problem), &opts).expect("solvable over x");
    assert!(report.passed() && verify(&sol).passed());
    sol
}

fn scale_root(answer: &mut Answer, factor: &str) {
    let Answer::RootSet { roots, .. } = answer else {
        unreachable!()
    };
    roots[0].expr = Expr::mul(vec![roots[0].expr.clone(), expr(factor)]);
}

#[test]
fn roots_cannot_introduce_poles_or_new_parameters_that_cancel() {
    let sol = checked("{x-a=0}");
    for factor in [
        "{frac({a-2},{a-2})}",
        "{(a-2)^0}",
        "{frac({1},{(a-2)*frac({1},{a-2})})}",
        "{frac({a^2-2},{a^2-2})}",
        "{frac({(a^2-2)^2},{(a^2-2)^2})}",
        "{frac({z^2+1},{z^2+1})}",
        "{frac({x^2+1},{x^2+1})}",
    ] {
        let mut bad = sol.clone();
        scale_root(&mut bad.answer, factor);
        assert!(!verify(&bad).passed(), "{factor}");
    }
    let mut valid = sol.clone();
    scale_root(&mut valid.answer, "{frac({a^2+1},{a^2+1})}");
    assert!(verify(&valid).passed());
    let mut forged = sol;
    scale_root(&mut forged.answer, "{frac({a-2},{a-2})}");
    forged.domain.insert(Constraint::non_zero(expr("{a-2}")));
    assert!(!verify(&forged).passed());
}

#[test]
fn an_open_endpoint_must_still_be_defined() {
    let sol = checked("{x-a>0}");
    for endpoint in [
        "{a+frac({0},{a-2})}",
        "{a*(a-2)^0}",
        "{a*frac({(a^2-2)^2},{(a^2-2)^2})}",
        "{a*frac({x-a},{x-a})}",
    ] {
        let mut bad = sol.clone();
        let Answer::IntervalSet { intervals, .. } = &mut bad.answer else {
            unreachable!()
        };
        intervals[0] = Interval::new(Bound::open(expr(endpoint)), Bound::pos_inf()).expect("ray");
        assert!(!verify(&bad).passed(), "{endpoint}");
    }
}

#[test]
fn guard_proves_the_denominator_only_on_its_own_branch() {
    let sol = checked("{(x-a)*(x-b)=0}");
    for (op, defined) in [(RelOp::Eq, false), (RelOp::Neq, true)] {
        let mut edited = sol.clone();
        let Answer::Conditional { branches } = &mut edited.answer else {
            unreachable!()
        };
        let b = branches
            .iter_mut()
            .find(|b| b.condition.guards().iter().any(|g| g.op() == op))
            .expect("branch");
        scale_root(&mut b.answer, "{frac({a-b},{a-b})}");
        assert_eq!(verify(&edited).passed(), defined, "{op:?}");
    }
}

#[test]
fn a_sample_cannot_certify_a_factored_endpoint_at_an_irrational_pole() {
    let mut sol = checked("{(x-a)*(x-1)*(x+2)>0}");
    let Answer::Conditional { branches } = &mut sol.answer else {
        unreachable!()
    };
    let mut count = 0;
    for branch in branches {
        let Answer::IntervalSet { intervals, .. } = &mut *branch.answer else {
            unreachable!()
        };
        for iv in intervals {
            if iv.lower() == &Bound::open(Expr::sym("a")) && iv.upper() == &Bound::pos_inf() {
                *iv = Interval::new(
                    Bound::open(expr("{a*frac({a^2-2},{a^2-2})}")),
                    Bound::pos_inf(),
                )
                .expect("ray");
                count += 1;
            }
        }
    }
    assert_eq!(count, 1);
    assert!(!verify(&sol).passed());
}

#[test]
fn an_assignment_must_exist_at_each_regular_parameter() {
    let problem = expr("{system({x+y=1},{a*x+y=2})}");
    let opts = Opts::new().with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let (mut sol, report) = solve_with_report(&problem, &opts).expect("linear system");
    assert!(report.passed());
    let Answer::Conditional { branches } = &mut sol.answer else {
        unreachable!()
    };
    let mut count = 0;
    for b in branches {
        if let Answer::SystemSolution { assignments, .. } = &mut *b.answer {
            let value = assignments.get_mut(&SymbolId::new("x")).expect("pivot");
            *value = Expr::mul(vec![value.clone(), expr("{(a-2)^0}")]);
            count += 1;
        }
    }
    assert_eq!(count, 1);
    assert!(!verify(&sol).passed());
}

#[test]
fn the_regular_system_locus_cannot_be_extended_with_an_unrelated_assumption() {
    for input in [
        "{system({a*x-b*y=-1},{a*x+b*y=7})}",
        "{system({a*x=1},{b*y=1},{z=1})}",
        "{system({frac({1},{x})+frac({1},{y})=a},{frac({1},{x})-frac({1},{y})=b})}",
    ] {
        let (mut sol, report) =
            solve_with_report(&expr(input), &Opts::new()).expect("regular system");
        assert!(report.passed() && verify(&sol).passed());
        let pole = expr("{a-2}");
        let factor = Expr::mul(vec![pole.clone(), Expr::pow(pole.clone(), Expr::int(-1))]);
        let corrupt = |answer: &mut Answer| {
            let assignments = match answer {
                Answer::SolutionTuples { tuples, .. } => &mut tuples[0],
                Answer::SystemSolution { assignments, .. } => assignments,
                _ => unreachable!(),
            };
            let x = assignments.get_mut(&SymbolId::new("x")).expect("pivot");
            *x = Expr::mul(vec![x.clone(), factor.clone()]);
            Expr::system(
                assignments
                    .iter()
                    .map(|(var, f)| Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), f.clone()))
                    .collect(),
            )
        };
        if let Answer::Conditional { branches } = &mut sol.answer {
            let regular=branches.iter_mut().find(|b|matches!(&*b.answer,Answer::SystemSolution{free_vars,..} if free_vars.is_empty())).expect("regular case");
            regular.steps[0].after = corrupt(&mut regular.answer);
        } else {
            corrupt(&mut sol.answer);
        }
        assert!(!verify(&sol).passed(), "{input}");
        sol.domain.insert(Constraint::non_zero(pole));
        assert!(!verify(&sol).passed(), "{input}");
    }
}

#[test]
fn a_rational_logarithm_must_keep_its_exceptional_base() {
    let mut sol = checked("{log({x},{3})+3*log({x},{a})+log({x},{9})=5}");
    let Answer::Conditional { branches } = &mut sol.answer else {
        unreachable!()
    };
    let mut edited = 0;
    for b in branches {
        if matches!(*b.answer, Answer::RootSet { .. }) {
            // log_3(a)+1 is zero at 1/3, a regular parameter of the original problem.
            scale_root(&mut b.answer, "{(log({a},{3})+1)^0}");
            edited += 1;
        }
    }
    assert_eq!(edited, 1);
    assert!(!verify(&sol).passed());
}

#[test]
fn an_integer_tag_does_not_remove_the_need_to_check_symbolic_guards() {
    for q in ["{x-a>0}", "{x-a=0}"] {
        let mut sol = checked(q);
        sol.domain.base_set = math_core::BaseSet::Integer;
        assert!(!verify(&sol).passed());
        match &mut sol.answer {
            a @ Answer::RootSet { .. } => scale_root(a, "{(a-2)^0}"),
            Answer::IntervalSet { intervals, .. } => {
                intervals[0] =
                    Interval::new(Bound::open(expr("{a*(a-2)^0}")), Bound::pos_inf()).expect("ray")
            }
            _ => unreachable!(),
        }
        assert!(!verify(&sol).passed());
    }
}
