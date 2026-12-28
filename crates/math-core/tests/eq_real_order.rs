//! Exact real-line partition solutions and adversarial verification checks
//! for univariate radical equations.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Bound, Completeness, Confidence, Expr, Interval, Obligation, Opts, Solution,
    StepDetail, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn parse(src: &str) -> Expr {
    to_expr(&parse_protocol(src).unwrap()).unwrap()
}

fn solve_proved(src: &str) -> Solution {
    let expr = parse(src);
    let sol = solve(&expr, &Opts::default()).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    assert!(verify(&sol).passed(), "{src}: verify failed");
    assert_eq!(sol.confidence, Confidence::Proved, "{src}: not Proved");
    sol
}

fn assert_intervals(src: &str, expected: &[Interval]) -> Solution {
    let sol = solve_proved(src);
    match &sol.answer {
        Answer::IntervalSet { intervals, .. } => {
            assert_eq!(intervals, expected, "{src}");
        }
        other => panic!("{src}: expected IntervalSet {expected:?}, got {other:?}"),
    }
    sol
}

fn assert_no_solution(src: &str) -> Solution {
    let sol = solve_proved(src);
    assert!(
        matches!(
            sol.answer,
            Answer::NoSolution {
                base_set: BaseSet::Real
            }
        ),
        "{src}: expected NoSolution, got {:?}",
        sol.answer
    );
    sol
}

fn assert_real_order(sol: &Solution, src: &str) {
    assert!(
        matches!(
            sol.steps.last().unwrap().obligation,
            Obligation::RealOrder(_)
        ),
        "{src}: expected RealOrder obligation, got {:?}",
        sol.steps.last().unwrap().obligation
    );
}

fn pt(n: i64) -> Interval {
    Interval::point(Expr::int(n))
}

fn pt_rat(n: i64, d: i64) -> Interval {
    Interval::point(Expr::rat(n, d))
}

fn open(n: i64) -> Bound {
    Bound::open(Expr::int(n))
}

fn closed(n: i64) -> Bound {
    Bound::closed(Expr::int(n))
}

#[test]
fn handoff_tangent_and_point_without_false_simplicity() {
    // Tangent root at x = 1 with no sign change; RealOrder represents it as [1, 1]
    // without claiming algebraic multiplicity 1.
    let s1 = assert_intervals("{root({2},{1+(root({2},{x})-1)^2})=1}", &[pt(1)]);
    assert_real_order(&s1, "tangent nested sqrt");

    // Reversed orientation and shifted negative scale: z = -2*x + 3 = 1 => x = 1.
    let s2 = assert_intervals("{1=root({2},{1+(root({2},{-2*x+3})-1)^2})}", &[pt(1)]);
    assert_real_order(&s2, "tangent shifted reversed");

    // (sqrt(x) - 1)^2 = 0 must also be proved with exact solution {1}.
    let s3 = solve_proved("{(root({2},{x})-1)^2=0}");
    match &s3.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(*completeness, Completeness::Complete);
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(1));
        }
        Answer::IntervalSet { intervals, .. } => {
            assert_eq!(intervals, &[pt(1)]);
        }
        other => panic!("unexpected answer for (sqrt(x)-1)^2=0: {other:?}"),
    }
}

#[test]
fn handoff_isolated_point_plus_ray_and_negative_scale() {
    let sol = assert_intervals(
        "{(x+1)*(root({2},{x^2})-x)=0}",
        &[pt(-1), Interval::new(closed(0), Bound::pos_inf()).unwrap()],
    );
    assert_real_order(&sol, "point plus ray");

    // Negative scale z = -2*x + 3 flips ray to (-inf, 3/2] and moves -1 to 2.
    let flipped = assert_intervals(
        "{0=((-2*x+3)+1)*(root({2},{(-2*x+3)^2})-(-2*x+3))}",
        &[
            Interval::new(Bound::neg_inf(), Bound::closed(Expr::rat(3, 2))).unwrap(),
            pt(2),
        ],
    );
    assert_real_order(&flipped, "point plus ray reversed negative scale");
}

#[test]
fn handoff_interval_with_hole_and_removed_endpoints() {
    let hole = assert_intervals(
        "{frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})-root({2},{2})})=0}",
        &[
            Interval::new(closed(0), open(2)).unwrap(),
            Interval::new(open(2), closed(5)).unwrap(),
        ],
    );
    assert_real_order(&hole, "interval with interior hole");

    // Hole at left endpoint c = 0 removes 0 -> (0, 5].
    let left_removed = assert_intervals(
        "{frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})})=0}",
        &[Interval::new(open(0), closed(5)).unwrap()],
    );
    assert_real_order(&left_removed, "left endpoint removed");

    // Hole at right endpoint c = 5 removes 5 -> [0, 5).
    let right_removed = assert_intervals(
        "{frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})-root({2},{5})})=0}",
        &[Interval::new(closed(0), open(5)).unwrap()],
    );
    assert_real_order(&right_removed, "right endpoint removed");

    // Hole outside [0, 5] at c = 7 preserves [0, 5].
    let outside = assert_intervals(
        "{0=frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})-root({2},{7})})}",
        &[Interval::new(closed(0), closed(5)).unwrap()],
    );
    assert_real_order(&outside, "hole outside interval");
}

#[test]
fn handoff_nested_conjugate_sum_regimes() {
    // 2a < b^2 < 4a: a = 3, b = 3 => x = 9*(12 - 9)/4 = 27/4.
    let mid = assert_intervals(
        "{root({2},{3+root({2},{x})})+root({2},{3-root({2},{x})})=3}",
        &[pt_rat(27, 4)],
    );
    assert_real_order(&mid, "nested conj interior");

    // b^2 = 2a: a = 2, b = 2 => x = 4.
    assert_intervals(
        "{root({2},{2+root({2},{x})})+root({2},{2-root({2},{x})})=2}",
        &[pt(4)],
    );

    // b^2 = 4a: a = 4, b = 4 => x = 0.
    assert_intervals(
        "{root({2},{4+root({2},{x})})+root({2},{4-root({2},{x})})=4}",
        &[pt(0)],
    );

    // b^2 < 2a: a = 3, b = 2 => empty.
    let low = assert_no_solution("{root({2},{3+root({2},{x})})+root({2},{3-root({2},{x})})=2}");
    assert_real_order(&low, "nested conj below range");

    // b^2 > 4a: a = 2, b = 3 => empty.
    let high = assert_no_solution("{root({2},{2+root({2},{x})})+root({2},{2-root({2},{x})})=3}");
    assert_real_order(&high, "nested conj above range");

    // Degenerate interval solution: sqrt(x + 2*sqrt(x-1)) + sqrt(x - 2*sqrt(x-1)) = 2 => [1, 2].
    let span = assert_intervals(
        "{root({2},{x+2*root({2},{x-1})})+root({2},{x-2*root({2},{x-1})})=2}",
        &[Interval::new(closed(1), closed(2)).unwrap()],
    );
    assert_real_order(&span, "nested conj interval");
}

#[test]
fn handoff_two_sqrt_sum_and_reciprocal_sqrt_regimes() {
    // sqrt(x) + sqrt(x+3) = 3 => x = 1; = 1 => empty; = -2 => empty.
    let s1 = solve_proved("{root({2},{x})+root({2},{x+3})=3}");
    assert!(matches!(
        s1.answer,
        Answer::RootSet {
            completeness: Completeness::Complete,
            ..
        } | Answer::IntervalSet { .. }
    ));
    assert_no_solution("{root({2},{x})+root({2},{x+3})=1}");
    assert_no_solution("{root({2},{x})+root({2},{x+3})=-2}");

    // sqrt(x/2) + sqrt(2/x) = a: a = 1 (empty), a = 2 (tangent x = 2), a = 5/2 (1/2 and 8).
    assert_no_solution("{root({2},{frac({x},{2})})+root({2},{frac({2},{x})})=1}");
    let eq2 = solve_proved("{root({2},{frac({x},{2})})+root({2},{frac({2},{x})})=2}");
    match &eq2.answer {
        Answer::IntervalSet { intervals, .. } => assert_eq!(intervals, &[pt(2)]),
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(*completeness, Completeness::Complete);
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(2));
        }
        other => panic!("unexpected answer for reciprocal a=2: {other:?}"),
    }
    let eq52 = solve_proved("{root({2},{frac({x},{2})})+root({2},{frac({2},{x})})=frac({5},{2})}");
    match &eq52.answer {
        Answer::IntervalSet { intervals, .. } => assert_eq!(intervals, &[pt_rat(1, 2), pt(8)]),
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(*completeness, Completeness::Complete);
            assert_eq!(roots.len(), 2);
        }
        other => panic!("unexpected answer for reciprocal a=5/2: {other:?}"),
    }
}

#[test]
fn restricted_identities_holes_and_retired_families() {
    // Identity on restricted domain [-1, +inf), never all reals.
    let id1 = assert_intervals(
        "{(root({2},{x+2})-root({2},{x+1}))*(root({2},{x+2})+root({2},{x+1}))=1}",
        &[Interval::new(closed(-1), Bound::pos_inf()).unwrap()],
    );
    assert_real_order(&id1, "restricted domain identity");

    // Identity on [0, +inf) minus hole 1.
    let id2 = assert_intervals(
        "{frac({x-1},{root({2},{x})-1})=root({2},{x})+1}",
        &[
            Interval::new(closed(0), open(1)).unwrap(),
            Interval::new(open(1), Bound::pos_inf()).unwrap(),
        ],
    );
    assert_real_order(&id2, "identity with single hole");

    // Identity with two holes at 1 and 4.
    let id3 = assert_intervals(
        "{frac({x-1},{root({2},{x})-1})-frac({x-4},{root({2},{x})-2})=-1}",
        &[
            Interval::new(closed(0), open(1)).unwrap(),
            Interval::new(open(1), open(4)).unwrap(),
            Interval::new(open(4), Bound::pos_inf()).unwrap(),
        ],
    );
    assert_real_order(&id3, "identity with two holes");

    // Replaces quad_rad_subst, bilinear_two_sqrt, and 3/4-sqrt reductions.
    let qrs = assert_intervals("{x^4+x^2+root({2},{x^4+x^2+2})=4}", &[pt(-1), pt(1)]);
    assert_real_order(&qrs, "quartic quad_rad_subst");

    let bil = assert_intervals(
        "{root({2},{x})-2*root({2},{x+15})=-7}",
        &[pt(1), pt_rat(121, 9)],
    );
    assert_real_order(&bil, "bilinear two-sqrt");

    let four_empty =
        assert_no_solution("{root({2},{x+1})+root({2},{x+6})=root({2},{x+2})+root({2},{x+5})}");
    assert_real_order(&four_empty, "four-sqrt empty");

    let four_root = assert_intervals(
        "{root({2},{x+1})+root({2},{x+16})=root({2},{x+4})+root({2},{x+9})}",
        &[pt(0)],
    );
    assert_real_order(&four_root, "four-sqrt single root");

    // Disconnected domain component switching: sqrt(x^2-4) = x-1 vs x+3 vs x-3.
    assert_intervals("{root({2},{x^2-4})=x-1}", &[pt_rat(5, 2)]);
    assert_intervals("{root({2},{x^2-4})=x+3}", &[pt_rat(-13, 6)]);
    assert_no_solution("{root({2},{x^2-4})=x-3}");
}

#[test]
fn adversarial_answer_mutations_are_rejected() {
    // 1. Dropping isolated point {-1} from {-1} U [0, +inf) fails.
    let mut drop_pt = solve_proved("{(x+1)*(root({2},{x^2})-x)=0}");
    assert_real_order(&drop_pt, "baseline mixed");
    drop_pt.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![Interval::new(closed(0), Bound::pos_inf()).unwrap()],
    };
    assert!(
        !verify(&drop_pt).passed(),
        "dropped isolated point accepted"
    );

    // 2. Filling hole in [0, 2) U (2, 5] -> [0, 5] fails.
    let mut fill_hole = solve_proved(
        "{frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})-root({2},{2})})=0}",
    );
    fill_hole.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![Interval::new(closed(0), closed(5)).unwrap()],
    };
    assert!(!verify(&fill_hole).passed(), "filled hole accepted");

    // 3. Flipping removed endpoint (0, 5] -> [0, 5] fails.
    let mut flip_end =
        solve_proved("{frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})})=0}");
    flip_end.answer = Answer::IntervalSet {
        var: SymbolId::new("x"),
        intervals: vec![Interval::new(closed(0), closed(5)).unwrap()],
    };
    assert!(
        !verify(&flip_end).passed(),
        "flipped open endpoint accepted"
    );

    // 4. Replacing tangent point [1, 1] with NoSolution fails.
    let mut false_empty = solve_proved("{root({2},{1+(root({2},{x})-1)^2})=1}");
    false_empty.answer = Answer::NoSolution {
        base_set: BaseSet::Real,
    };
    assert!(
        !verify(&false_empty).passed(),
        "false NoSolution on tangent point accepted"
    );

    // 5. Claiming RootSet under RealOrder (forging multiplicity) fails.
    let mut fake_rootset = solve_proved("{root({2},{1+(root({2},{x})-1)^2})=1}");
    let one_root = solve_proved("{x=1}");
    fake_rootset.answer = one_root.answer;
    assert!(
        !verify(&fake_rootset).passed(),
        "RootSet under RealOrder accepted"
    );
}

#[test]
fn adversarial_proof_and_chart_mutations_are_rejected() {
    // 6. Substituting NoSolutionProof or RootIsolation without proof fails.
    let mut fake_nosol =
        solve_proved("{root({2},{3+root({2},{x})})+root({2},{3-root({2},{x})})=2}");
    fake_nosol.steps.last_mut().unwrap().obligation = Obligation::NoSolutionProof;
    assert!(
        !verify(&fake_nosol).passed(),
        "unproved NoSolutionProof swap accepted"
    );

    let mut fake_complex =
        solve_proved("{root({2},{3+root({2},{x})})+root({2},{3-root({2},{x})})=2}");
    fake_complex.answer = Answer::NoSolution {
        base_set: BaseSet::Complex,
    };
    assert!(
        !verify(&fake_complex).passed(),
        "Complex NoSolution under RealOrder accepted"
    );

    // 7. Stripping domain guards fails.
    let mut no_dom = solve_proved(
        "{frac({root({2},{x^2})+root({2},{(x-5)^2})-5},{root({2},{x})-root({2},{2})})=0}",
    );
    no_dom.domain.constraints.clear();
    assert!(!verify(&no_dom).passed(), "stripped domain guards accepted");

    // 8. Dropping SignChart detail when all cuts are quadratic fails.
    let mut no_chart = solve_proved("{(x+1)*(root({2},{x^2})-x)=0}");
    no_chart.steps.last_mut().unwrap().detail = None;
    assert!(
        !verify(&no_chart).passed(),
        "missing representable SignChart accepted"
    );

    // 9. Flipping a point inclusion flag in SignChart fails.
    let mut bad_chart = solve_proved("{root({2},{1+(root({2},{x})-1)^2})=1}");
    if let Some(StepDetail::SignChart { points, .. }) =
        &mut bad_chart.steps.last_mut().unwrap().detail
    {
        for p in points.iter_mut() {
            p.included = !p.included;
        }
    }
    assert!(
        !verify(&bad_chart).passed(),
        "tampered SignChart inclusion accepted"
    );

    // 10. Swapping RealOrder proof from one equation to another fails.
    let donor = solve_proved("{root({2},{1+(root({2},{x})-1)^2})=1}");
    let mut victim = solve_proved("{root({2},{3+root({2},{x})})+root({2},{3-root({2},{x})})=3}");
    victim.steps.last_mut().unwrap().obligation = donor.steps.last().unwrap().obligation.clone();
    assert!(
        !verify(&victim).passed(),
        "cross-equation RealOrder witness accepted"
    );
}

#[test]
fn real_order_respects_complex_mode_and_target_var() {
    let expr = parse("{root({2},{x+1})+root({2},{x+6})=root({2},{x+2})+root({2},{x+5})}");
    // Complex mode must not use real-only RealOrder to claim NoSolution in C.
    let complex_opts = Opts::default().with_allow_complex(true);
    if let Ok(sol) = solve(&expr, &complex_opts) {
        assert!(!matches!(
            sol.steps.last().unwrap().obligation,
            Obligation::RealOrder(_)
        ));
    }
    // Mismatched target variable must fail cleanly.
    let wrong_var = Opts::default().with_target_var(SymbolId::new("y"));
    assert!(solve(&expr, &wrong_var).is_err());
}
