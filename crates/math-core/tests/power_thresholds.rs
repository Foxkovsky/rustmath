#![allow(clippy::unwrap_used, clippy::panic)]
use math_core::ast::{Answer, Bound, Confidence, Expr, Interval, Obligation, Opts, Solution};
use math_core::ast::{BaseSet, RealOrderProof, RelOp, StepDetail, SymbolId};
use math_core::{parse_protocol, solve, to_expr, verify};

fn exact(src: &str) -> Solution {
    let source = to_expr(&parse_protocol(src).unwrap()).unwrap();
    let sol = solve(&source, &Opts::default()).unwrap();
    assert!(verify(&sol).passed(), "{src}");
    assert_eq!(sol.confidence, Confidence::Proved, "{src}");
    assert!(
        matches!(&sol.steps.last().unwrap().obligation,
        Obligation::RealOrder(p) if matches!(p.as_ref(), RealOrderProof::LogCut { .. })),
        "{src}"
    );
    sol
}

fn checked(src: &str, expected: &[Interval]) {
    let sol = exact(src);
    let Answer::IntervalSet { intervals, .. } = sol.answer else {
        panic!("{src}: {:?}", sol.answer)
    };
    assert_eq!(intervals, expected, "{src}");
}

#[test]
fn reciprocal_power_products_reverse_the_comparison() {
    let r = Expr::root(
        Expr::int(2),
        Expr::log(Expr::rat(78125, 1458), Expr::rat(3, 2)),
    );
    let minus_r = Expr::mul(vec![Expr::int(-1), r.clone()]);
    checked(
        "{frac({2},{5})^(x^2-1)>frac({3},{5})^(x^2+6)}",
        &[Interval::new(Bound::open(minus_r.clone()), Bound::open(r.clone())).unwrap()],
    );
    checked(
        "{frac({3},{5})^(x^2+6)>=frac({2},{5})^(x^2-1)}",
        &[
            Interval::new(Bound::neg_inf(), Bound::closed(minus_r)).unwrap(),
            Interval::new(Bound::closed(r), Bound::pos_inf()).unwrap(),
        ],
    );
}

#[test]
fn inverse_log_bases_keep_the_strict_domain_cut() {
    let r = Expr::pow(Expr::int(4), Expr::log(Expr::int(5), Expr::rat(5, 4)));
    checked(
        "{log({x},{frac({1},{5})})+log({x},{4})>1}",
        &[Interval::new(Bound::open(r.clone()), Bound::pos_inf()).unwrap()],
    );
    checked(
        "{1>=log({x},{4})-log({x},{5})}",
        &[Interval::new(Bound::open(Expr::int(0)), Bound::closed(r)).unwrap()],
    );
}

fn reject(sol: &Solution, mutate: impl FnOnce(&mut Solution)) {
    let mut bad = sol.clone();
    mutate(&mut bad);
    assert!(!verify(&bad).passed());
}

#[test]
fn the_product_identity_binds_every_coefficient_and_the_complete_preimage() {
    let sol = exact("{frac({2},{5})^(x^2-1)>frac({3},{5})^(x^2+6)}");
    for s in [0, 1, -2, i32::MIN, i32::MAX] {
        reject(&sol, |bad| {
            bad.steps.last_mut().unwrap().obligation =
                Obligation::RealOrder(Box::new(RealOrderProof::LogCut { multiplier: s }));
        });
    }
    for y in [
        Expr::pow(Expr::sym("x"), Expr::int(4)),
        Expr::pow(Expr::add(vec![Expr::sym("x"), Expr::int(1)]), Expr::int(2)),
    ] {
        reject(&sol, |bad| {
            let Expr::Rel(_, coord, _) = &mut bad.steps.last_mut().unwrap().after else {
                panic!()
            };
            **coord = y;
        });
    }
    reject(&sol, |bad| {
        let Expr::Rel(op, _, _) = &mut bad.steps.last_mut().unwrap().after else {
            panic!()
        };
        *op = RelOp::Gt;
    });
    reject(&sol, |bad| {
        let Answer::IntervalSet { intervals, .. } = &mut bad.answer else {
            panic!()
        };
        intervals.push(Interval::point(Expr::int(20)));
    });
    reject(&sol, |bad| {
        bad.steps.last_mut().unwrap().before = Expr::int(0)
    });
}

#[test]
fn logs_require_the_original_domain_and_the_displayed_identity() {
    let sol = exact("{log({x},{frac({1},{5})})+log({x},{4})>1}");
    reject(&sol, |bad| bad.domain.constraints.clear());
    reject(&sol, |bad| {
        let Some(StepDetail::Calculations(lines)) = &mut bad.steps.last_mut().unwrap().detail
        else {
            panic!()
        };
        lines[0].chain[0] = Expr::int(4);
    });
    reject(&sol, |bad| {
        let Expr::Rel(_, y, _) = &mut bad.steps.last_mut().unwrap().after else {
            panic!()
        };
        **y = Expr::log(Expr::sym("x"), Expr::int(3));
    });
    reject(&sol, |bad| {
        let Answer::IntervalSet { intervals, .. } = &mut bad.answer else {
            panic!()
        };
        let end = Expr::pow(Expr::int(4), Expr::log(Expr::int(5), Expr::rat(5, 4)));
        intervals[0] = Interval::new(Bound::closed(end), Bound::pos_inf()).unwrap();
    });
}

#[test]
fn a_cancelled_factor_cannot_hide_a_hole_or_a_nonpositive_base() {
    let sol = exact("{frac({2},{5})^(x^2-1)>frac({3},{5})^(x^2+6)}");
    let x = Expr::sym("x");
    for factor in [
        Expr::pow(Expr::int(1), Expr::pow(x.clone(), Expr::int(-1))),
        Expr::pow(x.clone(), Expr::int(0)),
        Expr::pow(Expr::int(-2), x),
        Expr::int(0),
    ] {
        reject(&sol, |bad| {
            let Expr::Rel(_, l, r) = &mut bad.problem else {
                panic!()
            };
            **l = Expr::mul(vec![(**l).clone(), factor.clone()]);
            **r = Expr::mul(vec![(**r).clone(), factor]);
            bad.steps.last_mut().unwrap().before = bad.problem.clone();
        });
    }
}

#[test]
fn signed_odd_roots_and_translated_even_powers() {
    let edge = Expr::root(Expr::int(3), Expr::log(Expr::int(9), Expr::rat(9, 2)));
    checked(
        "{2^(frac({1},{2})x^3)>3^(x^3+1)}",
        &[Interval::new(
            Bound::neg_inf(),
            Bound::open(Expr::mul(vec![Expr::int(-1), edge])),
        )
        .unwrap()],
    );
    let r = Expr::root(Expr::int(2), Expr::log(Expr::int(3), Expr::rat(3, 2)));
    let lo = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), r.clone()]),
    ]);
    let hi = Expr::add(vec![Expr::int(1), r]);
    checked(
        "{2^((x-1)^2)>3^((x-1)^2-1)}",
        &[Interval::new(Bound::open(lo), Bound::open(hi)).unwrap()],
    );
}

#[test]
fn nested_signed_products_and_rational_log_coefficients() {
    let upper = Expr::pow(Expr::int(3), Expr::log(Expr::int(49), Expr::int(441)));
    checked(
        "{2*log({x},{7})-2*log({x},{frac({1},{3})})<=2}",
        &[Interval::new(Bound::open(Expr::int(0)), Bound::closed(upper)).unwrap()],
    );
    let lower = Expr::pow(Expr::int(2), Expr::log(Expr::int(9), Expr::int(12)));
    checked(
        "{frac({1},{2})*log({x},{2})+log({x},{3})>=1}",
        &[Interval::new(Bound::closed(lower), Bound::pos_inf()).unwrap()],
    );
}

// Direct power comparisons have priority in the solver. Replay the more
// general proposed cut too, including the coincident endpoints at zero.
fn zero_level(op: RelOp, intervals: Vec<Interval>) -> Solution {
    let mut sol = exact("{frac({2},{5})^(x^2-1)>frac({3},{5})^(x^2+6)}");
    let y = Expr::pow(Expr::sym("x"), Expr::int(2));
    let Expr::Rel(cmp, l, r) = &mut sol.problem else {
        panic!()
    };
    *cmp = op.converse();
    for term in [l, r] {
        let Expr::Pow(_, power) = term.as_mut() else {
            panic!()
        };
        **power = y.clone();
    }
    let base = Expr::rat(3, 2);
    let level = Expr::log(Expr::int(1), base.clone());
    let step = sol.steps.last_mut().unwrap();
    step.before = sol.problem.clone();
    step.after = Expr::rel(op, y, level.clone());
    let Some(StepDetail::Calculations(lines)) = &mut step.detail else {
        panic!()
    };
    lines[0].lhs = Some(Expr::pow(base, level));
    lines[0].chain[0] = Expr::int(1);
    sol.answer = if intervals.is_empty() {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        }
    } else {
        Answer::IntervalSet {
            var: SymbolId::new("x"),
            intervals,
        }
    };
    sol
}

#[test]
fn coincident_even_boundaries_preserve_the_isolated_point() {
    let zero = Bound::open(Expr::int(0));
    let all_but_zero = vec![
        Interval::new(Bound::neg_inf(), zero.clone()).unwrap(),
        Interval::new(zero, Bound::pos_inf()).unwrap(),
    ];
    let cases = [
        zero_level(RelOp::Lt, vec![]),
        zero_level(RelOp::Le, vec![Interval::point(Expr::int(0))]),
        zero_level(RelOp::Gt, all_but_zero),
        zero_level(RelOp::Ge, vec![Interval::all_reals()]),
    ];
    for sol in &cases {
        assert!(verify(sol).passed(), "{:?}", verify(sol));
        for other in &cases {
            if other.answer != sol.answer {
                reject(sol, |bad| bad.answer = other.answer.clone());
            }
        }
        reject(sol, |bad| {
            let step = bad.steps.last_mut().unwrap();
            let Expr::Rel(_, _, level) = &mut step.after else {
                panic!()
            };
            **level = Expr::log(Expr::int(1), Expr::int(1));
            let Some(StepDetail::Calculations(lines)) = &mut step.detail else {
                panic!()
            };
            lines[0].lhs = Some(Expr::pow(Expr::int(1), (**level).clone()));
        });
    }
}
