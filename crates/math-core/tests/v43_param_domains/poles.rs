//! Domain preservation in arithmetic and explicit set binders.
use super::{expr, replay_on, solve};
use math_core::{Answer, BaseSet, Bound, Expr, Interval, Opts, solve_with_report};

fn unique(body: &str) -> String {
    format!(
        "{{function({{exists_uniq_rel}},{{function({{set_in}},{{x}},{{function({{set_R}},{{0}})}})}},{{{body}}})}}"
    )
}

#[test]
fn reciprocal_of_a_reciprocal_does_not_restore_the_missing_point() {
    let claim = solve(&unique("x-a=0"));
    for body in [
        "frac({1},{frac({1},{x-a})})=0",
        "frac({x-a},{frac({1},{x-a})})=0",
        "frac({x-a},{frac({x-a-1},{x-a})})=0",
        "((x-a)^(-2))^(-1)=0",
        "(x-a)^0*(x-a)=0",
    ] {
        let q = unique(body);
        assert!(
            matches!(
                solve(&q).answer,
                Answer::NoSolution {
                    base_set: BaseSet::Real
                }
            ),
            "{q}"
        );
        assert!(!replay_on(claim.clone(), &q), "{q}");
    }
}

#[test]
fn a_moving_pole_may_collide_with_an_unrelated_root() {
    let left = Interval::new(Bound::neg_inf(), Bound::open(Expr::int(1))).expect("left");
    let right = Interval::new(Bound::open(Expr::int(1)), Bound::pos_inf()).expect("right");
    for factor in [
        "frac({1},{frac({1},{x-a})})",
        "(x-a)^0",
        "frac({1},{frac({1},{(x-a)^2})})",
        "frac({1},{frac({1},{a-1})})",
    ] {
        let q = unique(&format!("{factor}*(x-1)=0"));
        let sol = solve(&q);
        assert!(
            matches!(&sol.answer, Answer::IntervalSet { intervals, .. }
            if intervals == &[left.clone(),right.clone()]),
            "{q}: {:?}",
            sol.answer
        );
    }
}

#[test]
fn a_well_defined_denominator_must_keep_its_sign() {
    // At x=0, 1/(1/(x-a)) is positive iff a<0.
    for factor in [
        "frac({1},{frac({1},{x-a})})",
        "frac({1},{frac({1},{(x-a)^3})})",
    ] {
        let q = unique(&format!("system({{x=0}},{{{factor}>0}})"));
        let sol = solve(&q);
        let neg = Interval::new(Bound::neg_inf(), Bound::open(Expr::int(0))).expect("negative");
        assert!(
            matches!(sol.answer, Answer::IntervalSet { intervals, .. } if intervals == [neg]),
            "{q}"
        );
    }
}

#[test]
fn reserved_sets_have_one_literal_zero_argument() {
    for input in [
        "{function({forall_rel},{function({set_in},{x},{function({set_R},{0})})},{x^2+a>0})}",
        "{function({exists_rel},{function({set_in},{x},{function({set_Z},{0})})},{6*x^2+4*a^2+6*a*x-3*x-24*a+35<0})}",
        "{function({exists_uniq_rel},{function({set_in},{function({tuple_expr},{x},{y})},{function({set_R2},{0})})},{(2*x-1)^2+y^2=a})}",
    ] {
        let sol = solve(input);
        for fake in ["{1}", "{a}", "{0},{1}"] {
            let other = input.replacen("{0}", fake, 1);
            assert!(!replay_on(sol.clone(), &other), "{other}");
            assert!(
                solve_with_report(&expr(&other), &Opts::new()).is_err(),
                "{other}"
            );
        }
    }
}

#[test]
fn literal_root_is_excluded_when_a_zeroth_power_becomes_undefined() {
    use math_core::{Constraint, SymbolId, verify};
    let options = Opts::new().with_target_var(SymbolId::new("x"));
    let q = expr("{(x-a)^0*(x-1)=0}");
    let (sol, r) = solve_with_report(&q, &options).expect("guarded literal solution");
    assert!(r.passed() && verify(&sol).passed());
    let poly = |e: &Expr| {
        math_core::poly::MultiPoly::from_expr(e)
            .expect("budget")
            .expect("polynomial")
    };
    assert_eq!(sol.domain.constraints.len(), 1);
    assert!(
        matches!(sol.domain.constraints.first(), Some(Constraint::NonZero(e))
        if poly(e)==poly(&expr("{x-a}")))
    );
    let Answer::Conditional { branches } = sol.answer else {
        unreachable!()
    };
    assert_eq!(branches.len(), 2);
    for b in branches {
        assert_eq!(b.condition.guards().len(), 1);
        let guard = b.condition.guards().first().expect("single guard");
        assert_eq!(poly(guard.lhs()), poly(&expr("{a-1}")));
        match guard.op() {
            math_core::RelOp::Eq => assert!(matches!(*b.answer, Answer::NoSolution { .. })),
            math_core::RelOp::Neq => assert!(
                matches!(*b.answer,Answer::RootSet{roots,..} if roots.len()==1 && roots[0].expr==Expr::int(1))
            ),
            _ => unreachable!(),
        }
    }
}

#[test]
fn the_double_inverse_is_open_at_its_pole_even_for_a_closed_comparison() {
    use math_core::{SymbolId, verify};
    let options = Opts::new().with_target_var(SymbolId::new("x"));
    let q = expr("{frac({1},{frac({1},{x-a})})*(x-1)>=0}");
    let (mut sol, r) = solve_with_report(&q, &options).expect("guarded product");
    assert!(r.passed());
    let Answer::Conditional { branches } = &mut sol.answer else {
        unreachable!()
    };
    let mut changed = 0;
    for b in branches {
        let Answer::IntervalSet { intervals, .. } = &mut *b.answer else {
            unreachable!()
        };
        assert_eq!(intervals.len(), 2);
        for iv in intervals {
            if iv.lower() == &Bound::open(Expr::sym("a")) {
                *iv = Interval::new(Bound::closed(Expr::sym("a")), Bound::pos_inf())
                    .expect("right ray");
                changed += 1;
            }
        }
    }
    assert_eq!(changed, 1);
    assert!(!verify(&sol).passed());
}
