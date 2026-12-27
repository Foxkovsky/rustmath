//! Adversarial changes to the displayed case tree and its branch evidence.
use super::{nested, solve};
use crate::ast::{Answer, BranchConnector, CaseItem, Expr, RelOp, StepDetail};
use crate::verify;

fn swap_leaves(items: &mut [CaseItem]) {
    for item in items {
        match item {
            CaseItem::Group { children, .. } => swap_leaves(children),
            CaseItem::ConditionalLeaf { branch_index } if *branch_index < 2 => {
                *branch_index = 1 - *branch_index;
            }
            _ => {}
        }
    }
}

#[test]
fn case_tree_matches_guard_paths_and_covers_each_branch_once() {
    for input in ["{(a^2-4)*x^2+12*x+3=0}", "{(a^2-4)*x^2+11*x+3=0}"] {
        check_tree(input);
    }
}

fn check_tree(input: &str) {
    let sol = solve(input);
    assert!(nested(sol.clone()));
    for mode in ["swap", "drop", "dup", "and", "guard"] {
        let mut bad = sol.clone();
        let step = bad.steps.last_mut().expect("step");
        let Some(StepDetail::CaseSplit {
            items, connector, ..
        }) = &mut step.detail
        else {
            panic!("case tree")
        };
        match mode {
            "swap" => swap_leaves(items),
            "drop" => {
                items.pop();
            }
            "dup" => items.push(items[0].clone()),
            "and" => *connector = BranchConnector::And,
            _ => {
                let CaseItem::Group { guard, .. } = &mut items[0] else {
                    panic!("guard")
                };
                *guard = crate::ast::Guard::zero(Expr::int(0));
            }
        }
        assert_ne!(bad.steps, sol.steps, "{mode}");
        assert!(!verify(&bad).passed(), "{input}: {mode}");
        assert!(!nested(bad), "{input}: nested {mode}");
    }
}

#[test]
fn split_step_cannot_introduce_an_unrelated_equation() {
    for input in [
        "{(a^2-4)*x^2+12*x+3=0}",
        "{(a^2-4)*x^2+12*x+3>0}",
        "{(a^2-4)*x^2+11*x+3=0}",
    ] {
        let mut sol = solve(input);
        let split = sol.steps.last_mut().expect("split");
        split.after = Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1));
        assert!(!verify(&sol).passed(), "{input}");
    }
}

#[test]
fn ordinary_symbolic_leaves_cannot_swap_their_answers_inside_a_subproof() {
    let mut sol = solve("{(a^2-4)*x^2+11*x+3=0}");
    assert!(nested(sol.clone()));
    let Answer::Conditional { branches } = &mut sol.answer else {
        panic!("conditional answer")
    };
    let root = branches
        .iter_mut()
        .find_map(|branch| match branch.answer.as_mut() {
            Answer::RootSet { roots, .. } => roots.first_mut(),
            _ => None,
        })
        .expect("symbolic root");
    root.expr = Expr::int(7);
    assert!(!nested(sol));
}

#[test]
fn segment_endpoints_must_be_ordered_throughout_the_guard() {
    let mut sol = solve("{x^2<a}");
    let branch = super::branch_mut(&mut sol, 1);
    let Answer::IntervalSet { intervals, .. } = &mut *branch.answer else {
        panic!("segment")
    };
    let [iv] = intervals.as_mut_slice() else {
        panic!("single interval")
    };
    *iv = crate::Interval::new(iv.upper().clone(), iv.lower().clone()).expect("symbolic bounds");
    assert!(!verify(&sol).passed());
    assert!(!nested(sol));
}

#[test]
fn rays_cannot_overlap_after_exchanging_their_finite_bounds() {
    for input in ["{x^2>a}", "{(x-a)*(x-1)>0}"] {
        let mut sol = solve(input);
        let branch = super::branch_mut(&mut sol, 2);
        let Answer::IntervalSet { intervals, .. } = &mut *branch.answer else {
            panic!("rays")
        };
        let [l, r] = intervals.as_mut_slice() else {
            panic!("two rays")
        };
        let (small, large) = (l.upper().clone(), r.lower().clone());
        *l = crate::Interval::new(l.lower().clone(), large).expect("left");
        *r = crate::Interval::new(small, r.upper().clone()).expect("right");
        assert!(!verify(&sol).passed(), "{input}");
        assert!(!nested(sol), "{input}");
    }
}
