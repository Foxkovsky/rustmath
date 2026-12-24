//! Adversarial TCB regression tests closing audit findings C1-C3 and M1-M3:
//! - C1: negative constant numerator/denominator sign preservation in log-sum inequalities
//! - C2: fail-closed `DomainFilter` rejection of discarded valid or unevaluable candidates
//! - C3: symbolic endpoint ordering (`lo < hi`) on parametric quadratic inequalities
//! - M1: ordering, span, disjointness, and complement completeness on periodic trig intervals
//! - M2: `Pow(base, exp)` radical recursion guard in nested-sqrt implication checks
//! - M3: `cos(2u)` and mixed `sin^2`/`cos^2` emptiness certification for `NoSolution`.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::{
    Answer, BaseSet, Bound, Endpoint, Expr, Interval, Obligation, Opts, Solution, SymbolId,
    parse_protocol, solve_with_report, to_expr_for_solve, verify,
};

fn parse(proto: &str) -> Expr {
    let node = parse_protocol(proto).expect("valid protocol");
    to_expr_for_solve(&node).expect("valid expr")
}

fn solve_ok(proto: &str, opts: &Opts) -> Solution {
    let expr = parse(proto);
    let (solution, report) =
        solve_with_report(&expr, opts).unwrap_or_else(|e| panic!("failed to solve {proto}: {e:?}"));
    assert!(
        report.passed(),
        "verification failed for {proto}: {:?}",
        report.step_reports
    );
    solution
}

#[test]
fn c1_log_sum_negative_constant_numerator_preserves_sign() {
    let opts = Opts::new();
    // 1 / (2 - x) = (-1) / (x - 2) has a negative degree-0 numerator.
    let sat = solve_ok("{ln({x}) < ln({1/(2 - x)})}", &opts);
    assert!(
        matches!(sat.answer, Answer::IntervalSet { ref intervals, .. } if intervals.len() == 2),
        "expected (0, 1) U (1, 2), got {:?}",
        sat.answer
    );
    let empty = solve_ok("{ln({x}) > ln({1/(2 - x)})}", &opts);
    assert!(matches!(
        empty.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));

    // Adversarial: forging NoSolution on satisfiable ln(x) < ln(1/(2-x)) must fail.
    let mut forged_empty = sat.clone();
    forged_empty.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(
        !verify(&forged_empty).passed(),
        "forged NoSolution on satisfiable negative-const log inequality must fail"
    );

    // Adversarial: forging satisfiable intervals on empty ln(x) > ln(1/(2-x)) must fail.
    let mut forged_sat = empty;
    forged_sat.answer = sat.answer;
    assert!(
        !verify(&forged_sat).passed(),
        "forged intervals on empty negative-const log inequality must fail"
    );
}

#[test]
fn c2_domain_filter_fails_closed_on_valid_or_opaque_discards() {
    let opts = Opts::new();

    // Valid nested-sqrt root x = 2 cannot be silently moved into `discarded`.
    let mut nested = solve_ok("{root2({x + root2({x + 2})}) = 2}", &opts);
    let valid_root = match &nested.answer {
        Answer::RootSet { roots, .. } => roots[0].expr.clone(),
        other => panic!("expected RootSet, got {other:?}"),
    };
    for step in &mut nested.steps {
        if let Obligation::DomainFilter { discarded } = &mut step.obligation {
            discarded.push(valid_root.clone());
        }
    }
    assert!(
        !verify(&nested).passed(),
        "discarding a valid nested-sqrt root must be rejected"
    );

    // Unevaluable symbolic candidate in `discarded` must fail closed (cannot assume invalid).
    let mut opaque_discard = solve_ok("{root2({x + root2({x + 2})}) = 2}", &opts);
    let mut touched = false;
    for step in &mut opaque_discard.steps {
        if let Obligation::DomainFilter { discarded } = &mut step.obligation {
            discarded.push(Expr::sym("k"));
            touched = true;
        }
    }
    assert!(touched, "expected a DomainFilter step");
    assert!(
        !verify(&opaque_discard).passed(),
        "unevaluable discarded candidate must fail closed"
    );

    // Discarding a valid root of a fractional-exponent cube-root equation must fail.
    let mut cbrt = solve_ok("{(x + 2)^(1/3) + (x - 6)^(1/3) = 2}", &opts);
    let dropped = match &mut cbrt.answer {
        Answer::RootSet { roots, .. } => {
            assert!(!roots.is_empty());
            roots.pop().expect("root").expr
        }
        other => panic!("expected RootSet, got {other:?}"),
    };
    for step in &mut cbrt.steps {
        if let Obligation::DomainFilter { discarded } = &mut step.obligation {
            discarded.push(dropped.clone());
        }
    }
    assert!(
        !verify(&cbrt).passed(),
        "discarding a valid cube-root solution must be rejected"
    );
}

#[test]
fn c2_domain_filter_rejects_discarded_irrational_two_cbrt_roots() {
    let opts = Opts::new();
    // Exact audit exploit: forging DomainFilter on x^(1/3) + (3 - 2x)^(1/3) = 2 by keeping
    // only x = 1 and discarding valid irrational roots -224 +- sqrt(50301) must fail verification.
    let mut forged_irr = solve_ok("{(x + 2)^(1/3) + (x - 6)^(1/3) = 2}", &opts);
    let irr_problem = parse("{x^(1/3) + (3 - 2*x)^(1/3) = 2}");
    let irr_poly = parse("{x^3 + 447*x^2 - 573*x + 125 = 0}");
    let r_plus = parse("{-224 + root2({50301})}");
    let r_minus = parse("{-224 - root2({50301})}");
    forged_irr.problem = irr_problem.clone();
    if let Answer::RootSet { ref mut roots, .. } = forged_irr.answer {
        roots.truncate(1);
        roots[0].expr = Expr::int(1);
    }
    forged_irr.steps.retain(|s| {
        matches!(
            s.obligation,
            Obligation::ImplicationStep | Obligation::DomainFilter { .. }
        )
    });
    if let Some(first) = forged_irr.steps.first_mut() {
        first.before = irr_problem;
        first.after = irr_poly.clone();
    }
    if let Some(last) = forged_irr.steps.last_mut() {
        last.before = irr_poly.clone();
        last.after = irr_poly;
        last.obligation = Obligation::DomainFilter {
            discarded: vec![r_plus, r_minus],
        };
    }
    assert!(
        !verify(&forged_irr).passed(),
        "discarding valid irrational two_cbrt roots -224 +- sqrt(50301) must be rejected"
    );
}

#[test]
fn c3_parametric_branch_ineq_rejects_inverted_and_overlapping_intervals() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let sol = solve_ok("{a*x^2 - (a + 1)*x + 1 <= 0}", &opts);
    let Answer::Conditional { ref branches } = sol.answer else {
        panic!("expected Conditional");
    };
    assert_eq!(branches.len(), 5);

    // 1. Invert the finite segment [1/a, 1] -> [1, 1/a] on the `a > 1` branch.
    let mut inverted_seg = sol.clone();
    if let Answer::Conditional { ref mut branches } = inverted_seg.answer {
        let mut flipped = false;
        for br in branches {
            if let Answer::IntervalSet {
                ref mut intervals, ..
            } = *br.answer
                && intervals.len() == 1
                && matches!(intervals[0].lower().endpoint(), Endpoint::Finite(_))
                && matches!(intervals[0].upper().endpoint(), Endpoint::Finite(_))
                && intervals[0].lower() != intervals[0].upper()
            {
                let old = intervals[0].clone();
                intervals[0] = Interval::new(old.upper().clone(), old.lower().clone())
                    .expect("swapped bounds");
                flipped = true;
                break;
            }
        }
        assert!(flipped, "expected a finite non-degenerate segment branch");
    }
    assert!(
        !verify(&inverted_seg).passed(),
        "inverted symbolic segment [hi, lo] must be rejected"
    );

    // 2. Swap endpoints of the two rays (-inf, 1/a] U [1, +inf) -> (-inf, 1] U [1/a, +inf) on a < 0.
    let mut overlapping_rays = sol;
    if let Answer::Conditional { ref mut branches } = overlapping_rays.answer {
        let mut swapped = false;
        for br in branches {
            if let Answer::IntervalSet {
                ref mut intervals, ..
            } = *br.answer
                && intervals.len() == 2
            {
                let lo_bound = intervals[0].upper().clone();
                let hi_bound = intervals[1].lower().clone();
                intervals[0] = Interval::new(Bound::neg_inf(), hi_bound).expect("below ray");
                intervals[1] = Interval::new(lo_bound, Bound::pos_inf()).expect("above ray");
                swapped = true;
                break;
            }
        }
        assert!(swapped, "expected a two-rays branch");
    }
    assert!(
        !verify(&overlapping_rays).passed(),
        "overlapping symbolic rays (-inf, hi] U [lo, +inf) must be rejected"
    );
}

#[test]
fn m1_periodic_trig_ineq_rejects_inverted_duplicate_overlapping_and_incomplete() {
    let opts = Opts::new();
    let sol = solve_ok("{cos({2*x}) + sin({x}) > 0}", &opts);

    // 1. Drop one of the two solution intervals -> incomplete answer must fail.
    let mut incomplete = sol.clone();
    if let Answer::PeriodicIntervalSet {
        ref mut intervals, ..
    } = incomplete.answer
    {
        assert_eq!(intervals.len(), 2);
        intervals.pop();
    }
    assert!(
        !verify(&incomplete).passed(),
        "incomplete periodic interval set must be rejected"
    );

    // 2. Invert lower > upper on an interval -> must fail.
    let mut inverted = sol.clone();
    if let Answer::PeriodicIntervalSet {
        ref mut intervals, ..
    } = inverted.answer
    {
        let iv = &mut intervals[0];
        std::mem::swap(&mut iv.lower, &mut iv.upper);
    }
    assert!(
        !verify(&inverted).passed(),
        "inverted periodic interval lower > upper must be rejected"
    );

    // 3. Duplicate an interval -> must fail.
    let mut duplicate = sol.clone();
    if let Answer::PeriodicIntervalSet {
        ref mut intervals, ..
    } = duplicate.answer
    {
        let copy = intervals[0].clone();
        intervals.push(copy);
    }
    assert!(
        !verify(&duplicate).passed(),
        "duplicate periodic interval must be rejected"
    );

    // 4. Oversized span (> period) -> must fail.
    let mut oversized = sol;
    if let Answer::PeriodicIntervalSet {
        ref mut intervals, ..
    } = oversized.answer
    {
        let period = intervals[0].period.clone();
        intervals[0].lower = Expr::int(0);
        intervals[0].upper = Expr::mul(vec![Expr::int(2), period]);
        intervals[0].lower_closed = true;
        intervals[0].upper_closed = true;
    }
    assert!(
        !verify(&oversized).passed(),
        "oversized periodic interval span > period must be rejected"
    );
}

#[test]
fn m2_nested_radical_pow_containing_radical_is_rejected() {
    // Craft an equation where the RHS has a radical hidden inside an integer power:
    // sqrt(x + sqrt(x + 2)) = (sqrt(x) + 1)^2.
    // A forged ImplicationStep treating RHS as radical-free must fail verification.
    let mut sol = solve_ok("{root2({x + root2({x + 2})}) = 2}", &Opts::new());
    let bad_rhs = Expr::pow(
        Expr::add(vec![
            Expr::func(math_core::FuncKind::Sqrt, vec![Expr::sym("x")]),
            Expr::int(1),
        ]),
        Expr::int(2),
    );
    let lhs = match &sol.problem {
        Expr::Rel(_, l, _) => l.as_ref().clone(),
        _ => panic!("expected relation"),
    };
    let bad_problem = Expr::rel(math_core::RelOp::Eq, lhs, bad_rhs);
    sol.problem = bad_problem.clone();
    if let Some(first) = sol.steps.first_mut() {
        first.before = bad_problem;
    }
    assert!(
        !verify(&sol).passed(),
        "forged nested-sqrt implication with radical inside Pow base must fail"
    );
}

#[test]
fn m3_double_angle_and_mixed_quad_trig_no_solution_verified() {
    let opts = Opts::new();
    for proto in [
        "{cos({2*x}) + sin({x}) > 2}",
        "{2*cos({x})^2 + sin({x}) - 4 >= 0}",
        "{cos({2*x}) - 2*cos({x}) > 4}",
    ] {
        let sol = solve_ok(proto, &opts);
        assert!(
            matches!(
                sol.answer,
                Answer::NoSolution {
                    base_set: BaseSet::Real
                }
            ),
            "expected NoSolution for {proto}, got {:?}",
            sol.answer
        );
    }

    // Adversarial: forging NoSolution on satisfiable cos(2*x) + sin(x) > 0 must fail.
    let mut forged = solve_ok("{cos({2*x}) + sin({x}) > 0}", &opts);
    forged.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(
        !verify(&forged).passed(),
        "forged NoSolution on satisfiable double-angle trig inequality must fail"
    );
}
