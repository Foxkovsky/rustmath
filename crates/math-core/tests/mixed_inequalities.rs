//! Mixed-number comparisons from textbook paste.
#![allow(clippy::unwrap_used, clippy::panic)]

use math_core::ast::{Answer, Bound, CaseItem, Confidence, Expr, Interval, RelOp, StepDetail};
use math_core::{Opts, Solution, parse_protocol, solve, to_expr_for_solve, verify};

fn problem(text: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap()
}

fn checked(text: &str, lower: Bound, upper: Bound) -> Solution {
    let solution = solve(&problem(text), &Opts::new()).unwrap();
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(verify(&solution).passed());
    let Answer::IntervalSet { intervals, .. } = &solution.answer else {
        panic!("expected an interval for {text}");
    };
    assert_eq!(intervals, &[Interval::new(lower, upper).unwrap()]);
    solution
}

#[test]
fn conversion_preserves_direction_and_exact_value() {
    let solution = checked(
        "{x^2<=mfrac({2},{1},{4})}",
        Bound::closed(Expr::rat(-3, 2)),
        Bound::closed(Expr::rat(3, 2)),
    );
    assert_eq!(solution.steps[0].rule.as_str(), "arith_mixed_to_improper");
    for wrong in ["{x^2<9/4}", "{x^2<=8/4}"] {
        let mut tampered = solution.clone();
        tampered.steps[0].after = problem(wrong);
        assert!(!verify(&tampered).passed());
    }
}

#[test]
fn each_member_proves_its_own_mixed_divisor_conversion() {
    let mut solution = checked(
        "{system({<({0},{x/mfrac({11},{1},{9})})},{<=({x/mfrac({11},{1},{9})},{1})})}",
        Bound::open(Expr::int(0)),
        Bound::closed(Expr::rat(100, 9)),
    );
    let Some(StepDetail::CaseSplit { items, .. }) = &mut solution.steps[0].detail else {
        panic!("expected two inequalities");
    };
    assert_eq!(items.len(), 2);
    for item in items {
        let CaseItem::Branch { subproof, .. } = item else {
            panic!()
        };
        let step = &mut subproof.steps[0];
        assert_eq!(step.rule.as_str(), "arith_mixed_to_improper");
        let Expr::Rel(op, _, _) = &mut step.after else {
            panic!()
        };
        *op = RelOp::Gt;
    }
    assert!(!verify(&solution).passed());
}

#[test]
fn zero_denominator_or_divisor_cannot_produce_an_interval() {
    for text in [
        "{system({<({0},{x})},{<({x},{mfrac({1},{1},{0})})})}",
        "{x/mfrac({0},{0},{4})<1}",
    ] {
        assert!(solve(&problem(text), &Opts::new()).is_err());
    }
}
