//! Intersections with coefficients which change sign or vanish.
use super::{
    Answer, Bound, Expr, Interval, Rat, SymbolId, branches, intervals_of, matching, solve_for,
    verify,
};
use math_core::ast::RuleId;

const TWO: &str = "{system({a*x<1},{x>4a})}";
const REVERSED: &str = "{system({a*x>-1},{x+a>0})}";

fn witnesses(input: &str, expected: &[(i64, i64, &str)]) {
    let s = solve_for(input);
    for &(n, d, interval) in expected {
        let p = Rat::from_i64(n).checked_div(&Rat::from_i64(d)).unwrap();
        let bindings = std::collections::BTreeMap::from([(SymbolId::new("a"), p)]);
        let b = matching(branches(&s), &bindings);
        assert_eq!(
            intervals_of(&b.answer, &bindings).unwrap(),
            [interval],
            "{input}: a={n}/{d}"
        );
    }
}

#[test]
fn the_dominant_ray_changes_before_and_after_a_zero_coefficient() {
    for input in [TWO, "{system({8a<2*x},{-2*a*x>-2})}"] {
        witnesses(
            input,
            &[
                (-2, 1, "(-1/2, +inf)"),
                (-1, 2, "(-2, +inf)"),
                (-1, 4, "(-1, +inf)"),
                (0, 1, "(0, +inf)"),
                (1, 4, "(1, 4)"),
                (1, 2, "NoSolution"),
                (3, 1, "NoSolution"),
            ],
        );
        assert_eq!(branches(&solve_for(input)).len(), 4);
    }
    witnesses(
        REVERSED,
        &[
            (-2, 1, "NoSolution"),
            (-1, 1, "NoSolution"),
            (-1, 2, "(1/2, 2)"),
            (0, 1, "(0, +inf)"),
            (1, 2, "(-1/2, +inf)"),
            (1, 1, "(-1, +inf)"),
            (2, 1, "(-1/2, +inf)"),
        ],
    );
    assert_eq!(branches(&solve_for(REVERSED)).len(), 4);
}

#[test]
fn no_cancellation_when_the_coefficient_vanishes() {
    witnesses(
        "{system({a*x>=a},{x<=2})}",
        &[(-1, 1, "(-inf, 1]"), (0, 1, "(-inf, 2]"), (1, 1, "[1, 2]")],
    );
    witnesses(
        "{system({a*x>a},{x<=2})}",
        &[(-1, 1, "(-inf, 1)"), (0, 1, "NoSolution"), (1, 1, "(1, 2]")],
    );
    witnesses(
        "{system({a*x>=0},{a*x<=0})}",
        &[(-1, 1, "[0, 0]"), (0, 1, "(-inf, +inf)"), (1, 1, "[0, 0]")],
    );
}

#[test]
fn opposite_rays_can_meet_in_one_closed_point() {
    witnesses(
        "{system({a*x<=1},{x>=4*a},{x>0})}",
        &[
            (-3, 1, "(0, +inf)"),
            (0, 1, "(0, +inf)"),
            (1, 4, "[1, 4]"),
            (1, 2, "[2, 2]"),
            (1, 1, "NoSolution"),
        ],
    );
    witnesses(
        "{system({x>=0},{x>-a},{x<=a})}",
        &[
            (-1, 1, "NoSolution"),
            (0, 1, "NoSolution"),
            (1, 1, "[0, 1]"),
        ],
    );
}

#[test]
fn coefficient_drops_and_constant_rows_can_alternate() {
    witnesses(
        "{system({a*x>=0},{(a-1)*x<=0},{a>=0})}",
        &[
            (-1, 1, "NoSolution"),
            (0, 1, "[0, +inf)"),
            (1, 2, "[0, +inf)"),
            (1, 1, "[0, +inf)"),
            (2, 1, "[0, 0]"),
        ],
    );
    witnesses(
        "{system({a*x<=1},{a*x>=2})}",
        &[
            (-1, 1, "NoSolution"),
            (0, 1, "NoSolution"),
            (1, 1, "NoSolution"),
        ],
    );
}

#[test]
fn an_answer_cannot_drop_a_boundary_or_mislabel_its_justification() {
    let s = solve_for(TWO);
    for i in 0..branches(&s).len() {
        let mut bad = s.clone();
        let Answer::Conditional { branches } = &mut bad.answer else {
            panic!()
        };
        branches[i].steps[0].rule = RuleId::new("ineq_system_intersect");
        assert!(!verify(&bad).passed());
    }
    let mut bad = s;
    let Answer::Conditional { branches } = &mut bad.answer else {
        panic!()
    };
    let selected = branches
        .iter_mut()
        .find(|b| super::branch_matches(b, &super::values(&[("a", 0)])))
        .unwrap();
    let Answer::IntervalSet { intervals, .. } = selected.answer.as_mut() else {
        panic!()
    };
    intervals[0] = Interval::new(
        Bound::closed(Expr::mul(vec![Expr::int(4), Expr::sym("a")])),
        Bound::pos_inf(),
    )
    .unwrap();
    assert!(!verify(&bad).passed());
}

#[test]
fn the_split_and_its_domain_cannot_be_forged() {
    let source = solve_for(TWO);
    for f in [
        |s: &mut super::Solution| s.steps[0].rule = RuleId::new("other"),
        |s: &mut super::Solution| s.steps[0].args.push(Expr::int(42)),
        |s: &mut super::Solution| s.steps[0].detail = None,
        |s: &mut super::Solution| s.method = math_core::MethodId::ParametricStandard,
        |s: &mut super::Solution| {
            s.domain
                .insert(math_core::Constraint::non_zero(Expr::sym("a")));
        },
    ] {
        let mut bad = source.clone();
        f(&mut bad);
        assert!(!verify(&bad).passed());
    }
}

fn poison_upper(s: &super::Solution, replacement: Expr) {
    let mut bad = s.clone();
    let Answer::Conditional { branches } = &mut bad.answer else {
        panic!()
    };
    let selected = branches
        .iter_mut()
        .find(|b| super::branch_matches(b, &super::values(&[("a", 2)])))
        .unwrap();
    let Answer::IntervalSet { intervals, .. } = selected.answer.as_mut() else {
        panic!()
    };
    intervals[0] = Interval::new(Bound::neg_inf(), Bound::closed(replacement.clone())).unwrap();
    selected.steps[0].after = Expr::rel(super::RelOp::Le, Expr::sym("x"), replacement);
    assert!(!verify(&bad).passed());
}

#[test]
fn even_consistent_substitutions_must_match_on_the_entire_guard() {
    let source = solve_for("{system({x<=a},{x<=a+1})}");
    // All tests below also update the displayed conclusion. The claimed
    // endpoint must be defined everywhere, including at a cancelled pole.
    poison_upper(&source, super::expression("{a*(a-2)/(a-2)}"));
    poison_upper(&source, super::expression("{a+0/(a-2)}"));
    poison_upper(&source, super::expression("{a+a*(a-1)*(a+1)}"));
    poison_upper(&source, super::expression("{a+x}"));
    poison_upper(&source, super::expression("{a+b}"));
    let source = solve_for("{system({a*x<=a},{x<=2})}");
    poison_upper(&source, Expr::int(2));
}

#[test]
fn a_double_cut_and_two_irrational_switches_are_certified() {
    // At a=1 the first row is a false constant. The same answer
    // on either side cannot absorb this isolated empty fiber.
    let s = solve_for("{system({(a-1)^2*x<(a-1)^2},{x>=0})}");
    assert_eq!(branches(&s).len(), 3);
    witnesses(
        "{system({(a-1)^2*x<(a-1)^2},{x>=0})}",
        &[(0, 1, "[0, 1)"), (1, 1, "NoSolution"), (2, 1, "[0, 1)")],
    );
    let s = solve_for("{system({a*x<2},{x>a})}");
    assert_eq!(branches(&s).len(), 4);
    let mut bad = s.clone();
    let Answer::Conditional { branches } = &mut bad.answer else {
        panic!()
    };
    let first = branches[0].clone();
    for branch in branches.iter_mut() {
        if matches!(branch.answer.as_ref(), Answer::NoSolution { .. }) {
            *branch = first.clone();
            break;
        }
    }
    assert!(!verify(&bad).passed());
}

#[test]
fn same_direction_parametric_ray_systems() {
    // Merging the equality guard with either neighbor is allowed only if
    // it keeps the correct open/closed endpoint at the switch.
    for (problem, expected) in [
        (
            "{system({x>3},{x>a})}",
            [
                (2, 1, "(3, +inf)"),
                (3, 1, "(3, +inf)"),
                (4, 1, "(4, +inf)"),
            ],
        ),
        (
            "{system({x<=5},{x<a})}",
            [
                (4, 1, "(-inf, 4)"),
                (5, 1, "(-inf, 5)"),
                (6, 1, "(-inf, 5]"),
            ],
        ),
        (
            "{system({x>=2},{x>a})}",
            [
                (1, 1, "[2, +inf)"),
                (2, 1, "(2, +inf)"),
                (3, 1, "(3, +inf)"),
            ],
        ),
        (
            "{system({2*a+1<=x},{7-a<x})}",
            [
                (1, 1, "(6, +inf)"),
                (2, 1, "(5, +inf)"),
                (3, 1, "[7, +inf)"),
            ],
        ),
    ] {
        witnesses(problem, &expected);
        let source = solve_for(problem);
        for i in 0..branches(&source).len() {
            let mut missing = source.clone();
            let Answer::Conditional { branches } = &mut missing.answer else {
                panic!()
            };
            branches.remove(i);
            assert!(!verify(&missing).passed(), "{problem} missing branch {i}");
        }
    }
}
