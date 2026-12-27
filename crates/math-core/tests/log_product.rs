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
