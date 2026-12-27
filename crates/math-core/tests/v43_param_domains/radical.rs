//! Independent boundary values for the three ways a radical sign chart can change.
use super::{expr, replay_on, solve};
use math_core::{
    Answer, BaseSet, Bound, Expr, Interval, Opts, SymbolId, canon, num::Rat, poly::UniPoly,
    solve_with_report, verify,
};

fn exists(first: &str, second: &str) -> String {
    format!("{{function({{exists_rel}},{{x}},{{function({{and_rel}},{{{first}}},{{{second}}})}})}}")
}

fn assert_finite(input: &str, expected: &[Expr]) {
    let mut sol = solve(input);
    assert!(
        matches!(&sol.answer, Answer::RootSet { roots, .. }
        if roots.iter().map(|r| &r.expr).eq(expected)),
        "{input}: {:?}",
        sol.answer
    );
    sol.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(!verify(&sol).passed());
}

const FOUR: &str = "root2({(x^2-1)*(x^2-4)})=0";

#[test]
fn quartic_intersects_a_moving_line_at_every_real_root() {
    let input = exists("x=a", FOUR);
    assert_finite(&input, &[-2, -1, 1, 2].map(Expr::int));
    let shifted = input.replace("x^2-4", "x^2-9");
    assert!(!replay_on(solve(&input), &shifted));
}

#[test]
fn quartic_intersects_quadratics_with_or_without_a_common_factor() {
    // At x = ±1 or ±2 the equation a = -x - 2/x gives precisely ±3.
    assert_finite(&exists("x^2+a*x+2=0", FOUR), &[-3, 3].map(Expr::int));
    assert_finite(&exists("x^2=2a+1", FOUR), &[Expr::int(0), Expr::rat(3, 2)]);
    // x^4-6x²+1 is irreducible over Q as a polynomial in x².
    // On x²+a x-1=0 it reduces to (a²-4)x².
    let nonsplit = "root2({x^4-6*x^2+1})=0";
    assert_finite(&exists("x^2+a*x-1=0", nonsplit), &[-2, 2].map(Expr::int));
    let negative = format!("function({{and_rel}},{{x<0}},{{{FOUR}}})");
    assert_finite(
        &exists("(x-1)*(x-a)=0", &negative),
        &[-2, -1].map(Expr::int),
    );
}

#[test]
fn two_radicals_need_the_signs_of_both_coefficients_even_if_the_norm_vanishes() {
    // F is -2(x-2)(x+1) below -1, zero on [-1,0], and 2x(x-1) above 0.
    let f = "2+(x-1)*root2({x^2})+(x-2)*root2({(x+1)^2})";
    let some = exists("x>a", &format!("{f}=0"));
    let unique = some.replace("exists_rel", "exists_uniq_rel");
    let positive = format!(
        "{{function({{forall_rel}},{{x}},{{function({{implies_rel}},{{x>a}},{{{f}>0}})}})}}"
    );
    for (input, lo, hi) in [
        (&some, Bound::neg_inf(), Bound::open(Expr::int(1))),
        (
            &unique,
            Bound::closed(Expr::int(0)),
            Bound::open(Expr::int(1)),
        ),
        (&positive, Bound::closed(Expr::int(1)), Bound::pos_inf()),
    ] {
        let target = Interval::new(lo, hi).expect("interval");
        let answer = solve(input).answer;
        assert!(
            matches!(&answer, Answer::IntervalSet { intervals, .. } if intervals == &[target]),
            "{input}: {answer:?}"
        );
    }
    assert!(!replay_on(solve(&some), &unique));
}

#[test]
fn taking_a_reciprocal_twice_keeps_the_inner_pole() {
    let input = exists("x=a", "1+frac({1},{frac({1},{x})})=1");
    assert_eq!(
        solve(&input).answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    assert!(!replay_on(solve(&exists("x=a", "1+x=1")), &input));
}

#[test]
fn a_rational_term_inside_a_radical_sum_keeps_its_poles() {
    let input = exists("x=a", "root2({x^2})+frac({1},{frac({1},{x})})=0");
    let target = Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).expect("negative");
    assert!(
        matches!(solve(&input).answer, Answer::IntervalSet { intervals, .. } if intervals == [target])
    );
    assert!(!replay_on(
        solve(&exists("x=a", "root2({x^2})+x=0")),
        &input
    ));
}

fn at_p(expression: &Expr, p: i64) -> Expr {
    let apply = |args: &[Expr]| args.iter().map(|x| at_p(x, p)).collect::<Vec<_>>();
    let value = match expression {
        Expr::Symbol(s) if *s == SymbolId::new("p") => Expr::int(p),
        Expr::Add(xs) => Expr::add(apply(xs)),
        Expr::Mul(xs) => Expr::mul(apply(xs)),
        Expr::Func(kind, xs) => Expr::func(*kind, apply(xs)),
        Expr::Pow(b, e) => Expr::pow(at_p(b, p), at_p(e, p)),
        _ => expression.clone(),
    };
    canon(&value).expect("exact arithmetic")
}

#[test]
fn squaring_twice_must_preserve_the_transition_at_the_domain_edge() {
    let input = expr("{root2({p-x})+root2({p+x})=x}");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (mut sol, report) = solve_with_report(&input, &opts).expect("conditional solution");
    assert!(report.passed());
    let Answer::Conditional { branches } = &mut sol.answer else {
        unreachable!()
    };
    // At x=p the decreasing left side is sqrt(2p). A crossing occurs
    // iff p=0 or p>=2, and then x²(x²+4-4p)=0.
    for (p, expected) in [
        (-1, None),
        (0, Some(0)),
        (1, None),
        (2, Some(2)),
        (5, Some(4)),
        (10, Some(6)),
    ] {
        let mut selected = branches.iter().filter(|b| {
            b.condition.guards().iter().all(|guard| {
                let val = UniPoly::from_expr(guard.lhs(), &SymbolId::new("p"))
                    .expect("budget")
                    .expect("guard")
                    .eval_rat(&Rat::from_i64(p))
                    .expect("parameter");
                use math_core::RelOp::*;
                match guard.op() {
                    Eq => val.is_zero(),
                    Neq => !val.is_zero(),
                    Lt => val.is_negative(),
                    Le => !val.is_positive(),
                    Gt => val.is_positive(),
                    Ge => !val.is_negative(),
                    _ => false,
                }
            })
        });
        let a = &*selected.next().expect("covered").answer;
        assert!(selected.next().is_none());
        let root = match a {
            Answer::RootSet { roots, .. } if roots.len() == 1 => Some(at_p(&roots[0].expr, p)),
            Answer::NoSolution { .. } => None,
            _ => unreachable!(),
        };
        assert_eq!(root, expected.map(Expr::int), "p={p}");
    }
    let before = branches.clone();
    for b in branches.iter_mut() {
        if let Answer::RootSet { roots, .. } = &mut *b.answer
            && roots[0].expr.free_symbols().contains(&SymbolId::new("p"))
        {
            roots[0].expr = Expr::sym("p");
        }
    }
    assert_ne!(&before, branches);
    assert!(!verify(&sol).passed());
}

#[test]
fn a_zero_power_cannot_fill_in_a_missing_radical_solution() {
    // At x=0 the formal equality is 0+1=1, but 0^0 is undefined.
    let input = exists("x=a", "root2({x^2})+x^0=1");
    assert_eq!(
        solve(&input).answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    );
    assert!(!replay_on(
        solve(&exists("x=a", "root2({x^2})+1=1")),
        &input
    ));
    let rational = exists("x=a", "(frac({x-1},{x+1}))^0=1");
    let left = Bound::open(Expr::int(-1));
    let right = Bound::open(Expr::int(1));
    let expected = [
        Interval::new(Bound::neg_inf(), left.clone()).expect("left"),
        Interval::new(left, right.clone()).expect("center"),
        Interval::new(right, Bound::pos_inf()).expect("right"),
    ];
    assert!(
        matches!(solve(&rational).answer, Answer::IntervalSet { intervals,..} if intervals==expected)
    );
}
