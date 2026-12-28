//! End-to-end verification of odd and even nth-root radical inequalities.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Bound, Confidence, Endpoint, Expr, Interval, MethodId, Obligation, Opts,
    RealOrderProof, StepDetail,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn solve_proved(input: &str) -> Vec<Interval> {
    let parsed = parse_protocol(input).unwrap();
    let expr = to_expr(&parsed).unwrap();
    let sol = solve(&expr, &Opts::default()).unwrap();
    let report = verify(&sol);
    assert!(report.passed(), "{input}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved, "{input}");
    assert_eq!(sol.method, MethodId::InequalityTranscendental, "{input}");
    match sol.answer {
        Answer::IntervalSet { intervals, .. } => intervals,
        other => panic!("{input}: expected IntervalSet, got {other:?}"),
    }
}

#[test]
fn odd_nth_root_inequalities_solve_over_all_reals_without_domain_clipping() {
    // root(3, x - 1) < 2  =>  x < 9
    assert_eq!(
        solve_proved("{root({3},{x-1})<2}"),
        vec![Interval::new(Bound::neg_inf(), Bound::open(Expr::int(9))).unwrap()]
    );
    // root(3, x + 1) >= 2  =>  x >= 7
    assert_eq!(
        solve_proved("{root({3},{x+1})>=2}"),
        vec![Interval::new(Bound::closed(Expr::int(7)), Bound::pos_inf()).unwrap()]
    );
    // root(3, x - 2) > -1  =>  x > 1 (negative RHS allowed for odd roots)
    assert_eq!(
        solve_proved("{root({3},{x-2})>-1}"),
        vec![Interval::new(Bound::open(Expr::int(1)), Bound::pos_inf()).unwrap()]
    );
    // Fractional exponent form (x - 1)^(1/3) < 2  =>  x < 9
    assert_eq!(
        solve_proved("{(x-1)^(frac({1},{3}))<2}"),
        vec![Interval::new(Bound::neg_inf(), Bound::open(Expr::int(9))).unwrap()]
    );
}

#[test]
fn even_nth_root_inequalities_enforce_nonnegative_radicand_domain() {
    // root(4, x - 2) >= 3  =>  x >= 83
    assert_eq!(
        solve_proved("{root({4},{x-2})>=3}"),
        vec![Interval::new(Bound::closed(Expr::int(83)), Bound::pos_inf()).unwrap()]
    );
    // root(4, x + 2) <= 3  =>  [-2, 79]
    assert_eq!(
        solve_proved("{root({4},{x+2})<=3}"),
        vec![Interval::new(Bound::closed(Expr::int(-2)), Bound::closed(Expr::int(79))).unwrap()]
    );
    // root(4, x + 1) >= -2  =>  [-1, +inf) (always holds on domain x >= -1)
    assert_eq!(
        solve_proved("{root({4},{x+1})>=-2}"),
        vec![Interval::new(Bound::closed(Expr::int(-1)), Bound::pos_inf()).unwrap()]
    );
    // root(4, x + 1) < -2  =>  NoSolution
    let empty_expr = to_expr(&parse_protocol("{root({4},{x+1})<-2}").unwrap()).unwrap();
    let empty_sol = solve(&empty_expr, &Opts::default()).unwrap();
    assert!(verify(&empty_sol).passed());
    assert_eq!(
        empty_sol.answer,
        Answer::NoSolution {
            base_set: math_core::ast::BaseSet::Real
        }
    );
}

#[test]
fn verifier_rejects_forged_intervals_on_odd_and_even_nth_root_inequalities() {
    // Forged clipped domain [1, 9) for root(3, x - 1) < 2 must be rejected.
    let odd_expr = to_expr(&parse_protocol("{root({3},{x-1})<2}").unwrap()).unwrap();
    let mut forged_odd = solve(&odd_expr, &Opts::default()).unwrap();
    if let Answer::IntervalSet {
        ref mut intervals, ..
    } = forged_odd.answer
    {
        *intervals =
            vec![Interval::new(Bound::closed(Expr::int(1)), Bound::open(Expr::int(9))).unwrap()];
    }
    assert!(!verify(&forged_odd).passed());

    // Forged missing domain (-inf, 79] for root(4, x + 2) <= 3 must be rejected.
    let even_expr = to_expr(&parse_protocol("{root({4},{x+2})<=3}").unwrap()).unwrap();
    let mut forged_even = solve(&even_expr, &Opts::default()).unwrap();
    if let Answer::IntervalSet {
        ref mut intervals, ..
    } = forged_even.answer
    {
        *intervals = vec![Interval::new(Bound::neg_inf(), Bound::closed(Expr::int(79))).unwrap()];
    }
    assert!(!verify(&forged_even).passed());
}

#[test]
fn arithmetic_with_several_radicals_respects_order_and_original_holes() {
    let edge = |n| Bound::closed(Expr::int(n));
    let open = |n| Bound::open(Expr::int(n));
    for (input, lo, hi) in [
        (
            "{root({2},{x})+root({2},{x+3})<root({2},{2*x+7})}",
            edge(0),
            open(1),
        ),
        (
            "{root({2},{2+root({2},{x})})>root({2},{x})}",
            edge(0),
            open(4),
        ),
        (
            "{frac({1},{root({2},{x^2})-x})>0}",
            Bound::neg_inf(),
            open(0),
        ),
        (
            "{frac({root({2},{x})},{root({2},{x})+root({2},{x+3})})>=frac({1},{3})}",
            edge(1),
            Bound::pos_inf(),
        ),
    ] {
        assert_eq!(
            solve_proved(input),
            [Interval::new(lo, hi).unwrap()],
            "{input}"
        );
    }
}

#[test]
fn logarithmic_lift_keeps_the_order_proof_and_excluded_base() {
    // t = log_2(x+1) gives 3/2 (t + 1/t) >= sqrt(3), exactly t > 0.
    let input = "{log({8},{(x+1)^2})+3 log({x+1},{4})>=9^(frac({1},{4}))}";
    assert_eq!(
        solve_proved(input),
        [Interval::new(Bound::open(Expr::int(0)), Bound::pos_inf()).unwrap()]
    );
}

fn order_solution(input: &str) -> math_core::ast::Solution {
    let source = to_expr(&parse_protocol(input).unwrap()).unwrap();
    let result = solve(&source, &Opts::default()).unwrap();
    assert!(verify(&result).passed(), "{input}");
    assert_eq!(result.confidence, Confidence::Proved);
    result
}

#[test]
fn log_substitution_binds_every_coordinate_and_the_final_endpoint() {
    let original = order_solution("{log({8},{(x+1)^2})+3 log({x+1},{4})>=9^(frac({1},{4}))}");
    let nonnegative = Interval::new(Bound::closed(Expr::int(0)), Bound::pos_inf()).unwrap();
    for change in 0..4 {
        let mut forged = original.clone();
        let step = forged.steps.last_mut().unwrap();
        let Obligation::RealOrder(proof) = &mut step.obligation else {
            panic!()
        };
        let RealOrderProof::Logarithm { witness, intervals } = proof.as_mut() else {
            panic!()
        };
        match change {
            0 => witness.points.clear(),
            1 => intervals[0] = nonnegative.clone(),
            2 => {
                let Answer::IntervalSet {
                    intervals: outer, ..
                } = &mut forged.answer
                else {
                    panic!()
                };
                outer[0] = nonnegative.clone();
            }
            _ => forged.domain.constraints.clear(),
        }
        assert!(!verify(&forged).passed(), "accepted change {change}");
    }
}

#[test]
fn order_certificate_rejects_an_incomplete_cover_or_misleading_chart() {
    let source = "{root({2},{x})+root({2},{x+3})<root({2},{2*x+7})}";
    let original = order_solution(source);
    for change in 0..9 {
        let mut forged = original.clone();
        let step = forged.steps.last_mut().unwrap();
        let Obligation::RealOrder(proof) = &mut step.obligation else {
            panic!()
        };
        let RealOrderProof::Direct(w) = proof.as_mut() else {
            panic!()
        };
        let Some(StepDetail::SignChart {
            points, intervals, ..
        }) = &mut step.detail
        else {
            panic!()
        };
        match change {
            0 => w.points.clear(),
            1 => w.basis[0] = "5".to_owned(),
            2 => points[0].is_pole ^= true,
            3 => points[0].included ^= true,
            4 => intervals[0].selected ^= true,
            5 => intervals[0].test_point = Some(Expr::int(99)),
            6 => intervals[0].upper = Endpoint::Finite(Expr::int(41)),
            7 => {
                forged.answer = Answer::NoSolution {
                    base_set: BaseSet::Real,
                }
            }
            _ => forged.domain.constraints.clear(),
        }
        assert!(!verify(&forged).passed(), "accepted change {change}");
    }
}

#[test]
fn logarithmic_inverse_rejects_an_unrelated_power_and_a_negative_endpoint() {
    // The internal expression format puts the log argument first.
    for rhs in ["3", "root2({5})"] {
        let input = format!("{{log({{2}},{{x}})+log({{x}},{{2}})>={rhs}}}");
        let sol = order_solution(&input);
        for fake in [Expr::int(-1), Expr::int(3)] {
            let mut forged = sol.clone();
            let Answer::IntervalSet { intervals, .. } = &mut forged.answer else {
                panic!()
            };
            // 3 cannot be inverted as a rational power of 2.
            intervals[1] = Interval::new(Bound::closed(fake), Bound::pos_inf()).unwrap();
            assert!(!verify(&forged).passed(), "{input}");
        }
    }
}

#[test]
fn radical_order_checks_the_root_box_and_empty_set() {
    let mut sol = order_solution("{root2({x})+root2({x+3})>root2({2*x+4})}");
    // The two roots of 4x² + 12x - 1 are conjugates. Only one is in x >= 0.
    let Answer::IntervalSet { intervals, .. } = &mut sol.answer else {
        panic!()
    };
    let wrong = Expr::mul(vec![
        Expr::int(-1),
        Expr::add(vec![
            Expr::int(3),
            Expr::func(math_core::ast::FuncKind::Sqrt, vec![Expr::int(10)]),
        ]),
        Expr::pow(Expr::int(2), Expr::int(-1)),
    ]);
    intervals[0] = Interval::new(Bound::open(wrong), Bound::pos_inf()).unwrap();
    assert!(!verify(&sol).passed());
    let mut empty = order_solution("{root2({x})+root2({x+3})<root2({2*x+2})}");
    assert!(matches!(empty.answer, Answer::NoSolution { .. }));
    assert!(matches!(
        empty.steps.last().unwrap().obligation,
        Obligation::RealOrder(_)
    ));
    empty.answer = Answer::IntervalSet {
        var: math_core::ast::SymbolId::new("x"),
        intervals: vec![Interval::all_reals()],
    };
    assert!(!verify(&empty).passed());
}
