//! Changing sides must not change the orientation of a positive exponential product.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Bound, Confidence, Expr, Interval, Opts, Solution, SymbolId, Unsupported, to_expr,
};
use math_core::canon::surd::QuadSurd;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn solved(text: &str) -> Result<Solution, Unsupported> {
    let source = format!("{{{text}}}");
    let expr = to_expr(&parse_protocol(&source).unwrap()).unwrap();
    let result = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))?;
    assert!(verify(&result).passed(), "{source}");
    assert_eq!(result.confidence, Confidence::Proved, "{source}");
    Ok(result)
}

fn intervals(text: &str, expected: &[Interval]) -> Solution {
    let solution = solved(text).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    match &solution.answer {
        Answer::IntervalSet { var, intervals } => {
            assert_eq!(var, &SymbolId::new("x"));
            assert_eq!(intervals, expected, "{text}");
        }
        Answer::NoSolution { .. } if expected.is_empty() => {}
        other => panic!("{text}: {other:?}"),
    }
    solution
}

fn interval(a: Bound, b: Bound) -> Interval {
    Interval::new(a, b).unwrap()
}

fn open(n: i64) -> Bound {
    Bound::open(Expr::int(n))
}

fn product(p: &str, op: &str, expected: &[Interval]) {
    // 2 * (9/5)^350 < 2^351 < 7^250. The separate factor 3^700 overflows f64.
    let a = format!("2^({p})*3^(700*({p}))");
    let b = format!("5^(350*({p}))*7^(250*({p}))");
    let inverse = format!("5^(-350*({p}))*7^(-250*({p}))");
    intervals(&format!("{a}{op}{b}"), expected);
    intervals(&format!("{a}*{inverse}{op}1"), expected);
}

#[test]
fn the_same_linear_exponent_has_the_same_orientation_on_both_sides() {
    product("log({x},{11})", ">", &[interval(open(0), open(1))]);
    product(
        "log({x},{10})-1",
        ">=",
        &[interval(open(0), Bound::closed(Expr::int(10)))],
    );
}

#[test]
fn quadratic_exponents_keep_their_roots_and_their_sign_at_infinity() {
    product("log({x},{11})^2+1", ">", &[]);
    product(
        "log({x},{2})^2+log({x},{2})+1",
        "<",
        &[interval(open(0), Bound::pos_inf())],
    );
    let tenth = Expr::rat(1, 10);
    product(
        "log({x},{10})^2-1",
        ">",
        &[interval(Bound::open(tenth), open(10))],
    );
}

#[test]
fn flattening_a_log_power_cannot_turn_zero_to_the_zero_into_one() {
    for s in [
        "2^((log({x},{3}))^0+log({x},{3}))>1",
        "2^(0^0+log({x},{3}))>1",
    ] {
        match solved(s) {
            Err(Unsupported::OutOfScope(_) | Unsupported::NeedsAssumption { .. }) => {}
            Ok(answer) => match &answer.answer {
                Answer::IntervalSet { intervals, .. } => {
                    let nonconstant = [
                        interval(Bound::open(Expr::rat(1, 3)), open(1)),
                        interval(open(1), Bound::pos_inf()),
                    ];
                    let expected = if s.contains("0^0") {
                        &[][..]
                    } else {
                        &nonconstant[..]
                    };
                    assert_eq!(intervals, expected, "{s}");
                }
                Answer::NoSolution { .. } => assert!(s.contains("0^0")),
                other => panic!("{s}: {other:?}"),
            },
            Err(err) => panic!("{s}: {err:?}"),
        }
    }
}

#[test]
fn x_positive_does_not_make_x_minus_three_positive() {
    // (x-3)^2=x has two admissible roots (7±√13)/2. Both are positive.
    let src = "2^log({(x-3)^2},{3})=2^log({x},{3})";
    let solution = solved(src).unwrap();
    let Answer::RootSet {
        roots,
        completeness,
    } = solution.answer
    else {
        panic!("{:?}", solution.answer)
    };
    assert_eq!(roots.len(), 2, "{roots:?}");
    assert_eq!(completeness, math_core::ast::Completeness::Complete);
    for sign in ["+", "-"] {
        let q = format!("{{frac({{7{sign}root2({{13}})}},{{2}})}}");
        let expr = to_expr(&parse_protocol(&q).unwrap()).unwrap();
        let wanted = QuadSurd::try_from_expr(&expr).unwrap().unwrap();
        assert!(
            roots
                .iter()
                .any(|r| QuadSurd::try_from_expr(&r.expr).ok().flatten().as_ref() == Some(&wanted)),
            "{q}"
        );
    }
}

#[test]
fn the_checker_reconstructs_the_log_axis_instead_of_sampling_overflowing_terms() {
    use math_core::ast::{BaseSet, Constraint, Obligation, SignValue, StepDetail};
    let text = "2^(log({x},{10})^2-1)*3^(700*(log({x},{10})^2-1))>5^(350*(log({x},{10})^2-1))*7^(250*(log({x},{10})^2-1))";
    let original = intervals(text, &[interval(Bound::open(Expr::rat(1, 10)), open(10))]);
    for i in 0..10 {
        let mut bad = original.clone();
        let step = bad.steps.last_mut().unwrap();
        let Some(StepDetail::SignChart {
            points,
            intervals: cells,
            ..
        }) = step.detail.as_mut()
        else {
            panic!("missing evidence")
        };
        assert_eq!(points.len(), 3);
        assert!(points[0].is_pole);
        assert_eq!(cells[0].sign, SignValue::Undefined);
        assert_eq!(cells[2].sign, SignValue::Pos);
        match i {
            0 => points[0].is_pole = false,
            1 => points[1].included = true,
            2 => cells[2].sign = SignValue::Neg,
            3 => cells[1].selected = true,
            4 => cells[2].test_point = Some(Expr::int(99)),
            5 => bad.domain.constraints.clear(),
            6 => {
                bad.domain.insert(Constraint::positive(Expr::add(vec![
                    Expr::sym("x"),
                    Expr::int(-2),
                ])));
            }
            7 => {
                bad.answer = Answer::NoSolution {
                    base_set: BaseSet::Real,
                };
                step.obligation = Obligation::NoSolutionProof;
            }
            8 => {
                let Answer::IntervalSet { intervals: ans, .. } = &mut bad.answer else {
                    panic!()
                };
                *ans = vec![interval(open(0), open(10))];
            }
            _ => {
                let step = bad
                    .steps
                    .iter_mut()
                    .find(|s| s.rule.as_str() == "ineq_find_critical_points")
                    .unwrap();
                let Some(StepDetail::Calculations(lines)) = step.detail.as_mut() else {
                    panic!()
                };
                lines[0].chain = vec![Expr::int(42)];
            }
        }
        assert!(!verify(&bad).passed(), "mutation {i}");
    }
}

#[test]
fn an_empty_answer_cannot_smuggle_in_extra_premises() {
    use math_core::ast::Constraint;
    let text = "2^(log({x},{11})^2+1)*3^(700*(log({x},{11})^2+1))>5^(350*(log({x},{11})^2+1))*7^(250*(log({x},{11})^2+1))";
    let original = intervals(text, &[]);
    let mut bad = original.clone();
    bad.domain.insert(Constraint::positive(Expr::add(vec![
        Expr::sym("x"),
        Expr::int(-2),
    ])));
    assert!(!verify(&bad).passed());
    bad.domain.constraints.clear();
    assert!(!verify(&bad).passed());
}

#[test]
fn positive_log_axes_cover_square_roots_and_constant_signs() {
    intervals(
        "root2({x^(log({root2({x})},{2}))})>2",
        &[
            interval(open(0), Bound::open(Expr::rat(1, 4))),
            interval(open(4), Bound::pos_inf()),
        ],
    );
    intervals(
        "5*0.2^(log({x},{10}))>0.04^((log({x},{10}))^2)",
        &[interval(open(0), Bound::pos_inf())],
    );
}

fn root(q: i64, v: Expr) -> Expr {
    Expr::func(math_core::ast::FuncKind::Root, vec![Expr::int(q), v])
}

#[test]
fn iterated_inverse_logs_carry_both_ends_and_every_guard() {
    use math_core::ast::Constraint;
    let input = "log({log({log({x},{2})},{frac({4},{3})})},{2})";
    let hi = Expr::pow(Expr::int(2), Expr::rat(4, 3));
    let want = interval(open(2), Bound::open(hi.clone()));
    let result = intervals(&format!("{input}<0"), std::slice::from_ref(&want));
    intervals(&format!("0>{input}"), &[want]);
    intervals(
        &format!("{input}>=0"),
        &[interval(Bound::closed(hi.clone()), Bound::pos_inf())],
    );
    for (n, valid) in [(16, true), (17, false)] {
        let mut candidate = result.clone();
        let Answer::IntervalSet { intervals: iv, .. } = &mut candidate.answer else {
            panic!()
        };
        *iv = vec![interval(open(2), Bound::open(root(3, Expr::int(n))))];
        assert_eq!(verify(&candidate).passed(), valid);
    }
    for lower in [open(1), Bound::closed(Expr::int(2)), open(0)] {
        let mut bad = result.clone();
        let Answer::IntervalSet { intervals: iv, .. } = &mut bad.answer else {
            panic!()
        };
        *iv = vec![interval(lower, Bound::open(hi.clone()))];
        assert!(!verify(&bad).passed());
    }
    let mut bad = result.clone();
    bad.domain.insert(Constraint::positive(Expr::add(vec![
        Expr::sym("x"),
        Expr::int(-3),
    ])));
    assert!(!verify(&bad).passed());
    bad.domain.constraints.clear();
    assert!(!verify(&bad).passed());
}

#[test]
fn decreasing_log_layers_reverse_both_open_and_closed_ends() {
    intervals(
        "log({log({log({x},{5})},{frac({2},{3})})},{frac({1},{3})})>=0",
        &[interval(
            Bound::closed(Expr::pow(Expr::int(5), Expr::rat(2, 3))),
            open(5),
        )],
    );
    intervals(
        "log({log({log({log({x},{0.4})},{frac({1},{36})})},{0.5})},{3})>=0",
        &[interval(
            Bound::open(Expr::rat(2, 5)),
            Bound::closed(Expr::pow(Expr::rat(2, 5), Expr::rat(1, 6))),
        )],
    );
    intervals(
        "log({log({x},{0.5})},{3})<-1",
        &[interval(
            Bound::open(Expr::pow(Expr::rat(1, 2), Expr::rat(1, 3))),
            open(1),
        )],
    );
}

#[test]
fn a_base_indistinguishable_from_one_in_binary64_still_has_an_open_image() {
    let source = "log({log({x},{frac({9007199254740993},{9007199254740992})})},{3})<-1";
    let base = Expr::rat(9_007_199_254_740_993, 9_007_199_254_740_992);
    let end = Expr::pow(base.clone(), Expr::rat(1, 3));
    let mut result = intervals(source, &[interval(open(1), Bound::open(end))]);
    for (q, valid) in [(3, true), (4, false)] {
        let mut changed = result.clone();
        let Answer::IntervalSet { intervals, .. } = &mut changed.answer else {
            panic!()
        };
        *intervals = vec![interval(open(1), Bound::open(root(q, base.clone())))];
        assert_eq!(verify(&changed).passed(), valid);
    }
    result.answer = Answer::NoSolution {
        base_set: math_core::ast::BaseSet::Real,
    };
    result.steps.last_mut().unwrap().obligation = math_core::ast::Obligation::NoSolutionProof;
    assert!(!verify(&result).passed());
    intervals(
        "log({log({x},{2})},{3})<-1",
        &[interval(
            open(1),
            Bound::open(Expr::pow(Expr::int(2), Expr::rat(1, 3))),
        )],
    );
    intervals(
        "log({log({x},{2})},{3})>=-1",
        &[interval(
            Bound::closed(Expr::pow(Expr::int(2), Expr::rat(1, 3))),
            Bound::pos_inf(),
        )],
    );
}

#[test]
fn single_affine_logs_keep_their_general_power_endpoint() {
    solved("log({x},{5})<=frac({1},{3})").unwrap();
    solved("log({x},{5})>=frac({1},{7})").unwrap();
}

#[test]
fn a_double_zero_still_needs_its_boundary_even_for_an_empty_answer() {
    use math_core::ast::StepDetail;
    for (op, expected) in [
        ("<", vec![]),
        (">=", vec![interval(open(0), Bound::pos_inf())]),
        (
            "<=",
            vec![interval(
                Bound::closed(Expr::int(1)),
                Bound::closed(Expr::int(1)),
            )],
        ),
    ] {
        for t in ["log({x},{2})", "log({x},{frac({1},{2})})"] {
            let input = format!("2^({t}^2){op}1");
            let mut s = intervals(&input, &expected);
            let mut missing = s.clone();
            missing.steps.last_mut().unwrap().detail = None;
            assert!(!verify(&missing).passed(), "{input}");
            let Some(StepDetail::SignChart { points, .. }) =
                s.steps.last_mut().unwrap().detail.as_mut()
            else {
                panic!("no chart for {input}")
            };
            assert_eq!(points.len(), 2, "{input}");
            assert_eq!(points[1].value, Expr::int(1), "{input}");
            points[1].included = !points[1].included;
            assert!(!verify(&s).passed(), "{input}");
        }
    }
}

#[test]
fn scaled_rational_charts_preserve_orientation_and_original_factors() {
    use math_core::ast::StepDetail;
    let outside = [
        interval(Bound::neg_inf(), open(2)),
        interval(open(8), Bound::pos_inf()),
    ];
    let inside = [interval(open(2), open(8))];
    for (n, base, positive) in [
        (5, "frac({3},{10})", false),
        (3, "frac({3},{10})", true),
        (5, "frac({10},{3})", true),
    ] {
        let c = format!("log({{frac({{10}},{{7}})*(log({{{n}}},{{2}})-1)}},{{{base}}})");
        let value = format!("frac({{{c}}},{{(x-8)*(2-x)}})");
        for test in [format!("{value}>0"), format!("0<{value}")] {
            let sol = intervals(&test, if positive { &inside } else { &outside });
            assert!(
                sol.domain.constraints.iter().any(|guard|matches!(guard, math_core::ast::Constraint::NonZero(e) if e.free_symbols().contains(&SymbolId::new("x")))),
                "guard omitted for {test} {:?}",sol.domain
            );
            for guard in &sol.domain.constraints {
                if !matches!(guard, math_core::ast::Constraint::NonZero(e) if e.free_symbols().contains(&SymbolId::new("x")))
                {
                    continue;
                }
                let mut missing = sol.clone();
                missing.domain.constraints.remove(guard);
                assert!(!verify(&missing).passed(), "removed {guard:?} in {test}");
            }
            let mut corrupted = sol.clone();
            let step = corrupted
                .steps
                .iter_mut()
                .find(|s| matches!(s.detail, Some(StepDetail::SignChart { .. })))
                .unwrap();
            let Some(StepDetail::SignChart {
                points, intervals, ..
            }) = &mut step.detail
            else {
                unreachable!()
            };
            assert_eq!(points.len(), 2);
            assert!(points.iter().all(|p| p.is_pole && !p.included));
            intervals[0].selected = !intervals[0].selected;
            assert!(!verify(&corrupted).passed(), "{test}");
            let mut omitted = sol.clone();
            omitted.steps.last_mut().unwrap().detail = None;
            assert!(!verify(&omitted).passed(), "missing chart for {test}");
        }
    }
}

#[test]
fn zero_logarithm_and_cancellation_keep_excluded_points() {
    let c = "log({log({3},{3})},{2})";
    let zero = format!("frac({{{c}}},{{(x-1)^2}})");
    intervals(&format!("{zero}>0"), &[]);
    intervals(
        &format!("{zero}>=0"),
        &[
            interval(Bound::neg_inf(), open(1)),
            interval(open(1), Bound::pos_inf()),
        ],
    );
    let expr = "(1-root2({2}))*frac({(x-1)^3},{(x-1)^2})>=0";
    let mut sol = intervals(expr, &[interval(Bound::neg_inf(), open(1))]);
    let Answer::IntervalSet { intervals, .. } = &mut sol.answer else {
        unreachable!()
    };
    intervals[0] = interval(Bound::neg_inf(), Bound::closed(Expr::int(1)));
    assert!(!verify(&sol).passed());
}

#[test]
fn independent_holes_cannot_be_dropped_or_invented_in_a_scaled_fraction() {
    use math_core::ast::Constraint;
    let s = intervals(
        "root2({3})*frac({1},{x-2})*frac({1},{8-x})>=0",
        &[interval(open(2), open(8))],
    );
    for pole in [2, 8] {
        let mut bad = s.clone();
        bad.domain.constraints.clear();
        let other = Expr::add(vec![Expr::sym("x"), Expr::int(-pole)]);
        bad.domain.constraints.insert(Constraint::non_zero(other));
        assert!(!verify(&bad).passed());
    }
    let mut skipped = s.clone();
    let Answer::IntervalSet { intervals, .. } = &mut skipped.answer else {
        unreachable!()
    };
    *intervals = vec![interval(open(2), open(3)), interval(open(3), open(8))];
    assert!(!verify(&skipped).passed());
    let mut narrowed = s;
    narrowed
        .domain
        .constraints
        .insert(Constraint::non_zero(Expr::add(vec![
            Expr::sym("x"),
            Expr::int(-3),
        ])));
    assert!(!verify(&narrowed).passed());
}

#[test]
fn an_undefined_closed_factor_is_not_a_zero_coefficient() {
    for s in [
        "frac({x^2},{log({1},{3})})>=0",
        "0*log({-1},{2})*frac({1},{x-1})>=0",
    ] {
        if let Ok(sol) = solved(s) {
            assert!(
                matches!(sol.answer, Answer::NoSolution { .. }),
                "{s} {:?}",
                sol.answer
            );
        }
    }
}
