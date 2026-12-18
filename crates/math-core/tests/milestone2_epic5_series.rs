#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, Bound, CalcKind, Confidence, ConvergenceVerdict, Expr, Interval, Opts, SeriesTestKind,
    Solution, StepDetail,
};
use math_core::{canon, parse_protocol, solve, to_expr, verify};
fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn solved(input: &str) -> Solution {
    let s = solve(&expr(input), &Opts::new()).unwrap_or_else(|e| panic!("{input}: {e:?}"));
    assert!(verify(&s).passed());
    assert_eq!(s.confidence, Confidence::Proved);
    s
}

#[test]
fn taylor_coefficients_and_verified_derivatives() {
    for (input, expected) in [
        (
            "{taylor({(1+z)^a},{z},{0},{5})}",
            "{1+a*z+a*(a-1)*z^2/2+a*(a-1)*(a-2)*z^3/6+a*(a-1)*(a-2)*(a-3)*z^4/24+a*(a-1)*(a-2)*(a-3)*(a-4)*z^5/120}",
        ),
        (
            "{taylor({frac({1},{root2({9+z^2})})},{z},{0},{5})}",
            "{1/3-z^2/54+z^4/648}",
        ),
        (
            "{taylor({ln({z+root2({1+z^2})})},{z},{0},{5})}",
            "{z-z^3/6+3*z^5/40}",
        ),
    ] {
        let mut s = solved(input);
        let Answer::Expr(answer) = &s.answer else {
            panic!()
        };
        assert_eq!(canon(answer).unwrap(), canon(&expr(expected)).unwrap());
        let last = s.steps.last_mut().unwrap();
        let Some(StepDetail::Calculations(lines)) = &mut last.detail else {
            panic!()
        };
        assert!(lines.iter().any(|line| line.kind == CalcKind::Deriv));
        let wrong = Expr::add(vec![answer.clone(), Expr::int(1)]);
        s.answer = Answer::Expr(wrong.clone());
        last.after = wrong;
        assert!(!verify(&s).passed());
        let mut s = solved(input);
        let Some(StepDetail::Calculations(rows)) = &mut s.steps.last_mut().unwrap().detail else {
            panic!()
        };
        rows[1].chain = vec![Expr::int(17)];
        assert!(!verify(&s).passed());
    }
}

fn series(body: &str, start: i64) -> String {
    format!(r"{{sigma_def({{n}},{{{start}}},{{\infty}},{{{body}}})}}")
}
#[test]
fn telescoping_sum_retains_the_lower_boundary() {
    for (start, expected) in [(0, Expr::int(1)), (1, Expr::int(1)), (4, Expr::rat(1, 24))] {
        let mut s = solved(&series("frac({n},{factorial({n+1})})", start));
        let Answer::Series(a) = &mut s.answer else {
            panic!()
        };
        assert_eq!(a.sum, Some(expected));
        assert_eq!(a.test, SeriesTestKind::Telescoping);
        assert!(s.steps.len() >= 2);
        a.sum = Some(Expr::int(2));
        assert!(!verify(&s).passed());
    }
}
fn check_verdict(test: SeriesTestKind, examples: &[(&str, i64, bool)]) {
    for (body, start, converges) in examples {
        let mut s = solved(&series(body, *start));
        let Answer::Series(a) = &mut s.answer else {
            panic!()
        };
        assert_eq!(a.test, test, "{body}");
        let (yes, no) = (
            ConvergenceVerdict::ConvergesAbsolutely,
            ConvergenceVerdict::Diverges,
        );
        assert_eq!(a.verdict, if *converges { yes } else { no });
        assert!(s.steps.len() >= 2);
        a.verdict = if *converges { no } else { yes };
        assert!(!verify(&s).passed());
    }
}
#[test]
fn comparison_with_noninteger_p_and_small_angles() {
    check_verdict(
        SeriesTestKind::LimitComparison,
        &[
            ("frac({1},{root2({n*(n+1)})})", 1, false),
            ("frac({1},{root2({n*(n+1)*(n+2)})})", 1, true),
            (r"sin({frac({\pi},{n})})", 1, false),
            (r"n^2*(tan({frac({\pi},{n})}))^6", 3, true),
            ("root({3},{n^2})*atan({frac({1},{n^2})})", 1, true),
        ],
    );
}
#[test]
fn logarithmic_integral_threshold() {
    check_verdict(
        SeriesTestKind::IntegralTest,
        &[
            ("frac({ln({n})},{root({3},{n^2})})", 2, false),
            ("frac({1},{n*(ln({n}))^2})", 2, true),
            ("frac({1},{n*ln({n})})", 2, false),
        ],
    );
}
#[test]
fn successive_ratios_and_superexponential_roots() {
    check_verdict(
        SeriesTestKind::RatioTest,
        &[
            ("frac({n^n},{factorial({n})})", 1, false),
            ("frac({factorial({3*n+1})},{8^n*n^2})", 1, false),
            (r"frac({\e^(2*n+1)},{factorial({n})})", 1, true),
            ("frac({2^n},{(n+1)*3^n})", 1, true),
            ("frac({factorial({n})},{n^n})", 1, true),
        ],
    );
    check_verdict(
        SeriesTestKind::RootTest,
        &[(r"\e^(-n^2)", 1, true), (r"\e^(3*n^2-5)", 1, false)],
    );
}
#[test]
fn scaled_power_series_endpoint_tests() {
    for (body, lo, hi) in [
        ("frac({(x-2)^n},{n*3^n})", true, false),
        ("frac({(2-x)^n},{n*3^n})", false, true),
        ("frac({(x-2)^n},{n^2*3^n})", true, true),
    ] {
        let s = solved(&series(body, 1));
        let bound = |t: i64, closed: bool| {
            if closed {
                Bound::closed(Expr::int(t))
            } else {
                Bound::open(Expr::int(t))
            }
        };
        let interval = |a, b| Interval::new(bound(-1, a), bound(5, b)).unwrap();
        let Answer::Series(a) = &s.answer else {
            panic!()
        };
        assert_eq!(a.radius, Some(Expr::int(3)));
        assert_eq!(a.interval, Some(interval(lo, hi)));
        for (radius, i) in [
            (2, Some(interval(lo, hi))),
            (3, Some(interval(!lo, hi))),
            (3, Some(interval(lo, !hi))),
            (3, None),
        ] {
            let mut wrong = s.clone();
            let Answer::Series(a) = &mut wrong.answer else {
                panic!()
            };
            a.radius = Some(Expr::int(radius));
            a.interval = i;
            assert!(!verify(&wrong).passed());
        }
    }
}

#[test]
fn rejects_poles_negative_radicands_and_undefined_centers() {
    for (term, start) in [
        (r"n^2*(tan({frac({\pi},{n})}))^6", 2),
        ("frac({1},{n*(ln({n}))^2})", 1),
        ("frac({1},{root2({n*(n-100)})})", 1),
        ("frac({n^n},{factorial({n-1})})", 0),
        ("frac({(x-2)^n},{n*3^n})", 0),
    ] {
        assert!(solve(&expr(&series(term, start)), &Opts::new()).is_err());
    }
    for input in [
        "{taylor({(z-1)^a},{z},{0},{5})}",
        "{taylor({frac({1},{root2({z^2})})},{z},{0},{5})}",
    ] {
        assert!(solve(&expr(input), &Opts::new()).is_err());
    }
}

#[test]
fn rejects_fabricated_witnesses_and_complex_domains() {
    for (term, start) in [
        ("frac({n},{factorial({n+1})})", 1),
        (r"n^2*(tan({frac({\pi},{n})}))^6", 3),
        ("frac({n^n},{factorial({n})})", 1),
        ("frac({1},{n*(ln({n}))^2})", 2),
        ("frac({(x-2)^n},{n*3^n})", 1),
    ] {
        let s = solved(&series(term, start));
        for index in 0..s.steps.len() {
            let mut altered = s.clone();
            let Some(StepDetail::Calculations(rows)) = &mut altered.steps[index].detail else {
                panic!()
            };
            rows.last_mut().unwrap().chain = vec![Expr::int(42)];
            assert!(!verify(&altered).passed());
        }
        let mut altered = s.clone();
        altered.steps[0].args.push(Expr::int(42));
        assert!(!verify(&altered).passed());
        let mut complex = s;
        complex.domain.base_set = math_core::ast::BaseSet::Complex;
        assert!(!verify(&complex).passed());
    }
}

#[test]
fn rejects_forged_start_index_at_a_pole() {
    for term in [
        r"tan({frac({\pi},{n})})",
        "frac({1},{n*(ln({n}))^2})",
        "frac({(x-2)^n},{n*3^n})",
    ] {
        let mut solution = solved(&series(term, 3));
        solution.problem = expr(&series(term, 0));
        for step in &mut solution.steps {
            step.before = solution.problem.clone();
            step.after = solution.problem.clone();
        }
        assert!(!verify(&solution).passed());
    }
}

#[test]
fn rejects_hidden_holes_and_unrelated_derivatives() {
    let mut s = solved(&series("frac({(x-2)^n},{n*3^n})", 1));
    s.problem = expr(&series("frac({((x-2)^n)^(-1)},{1})^(-1)/(n*3^n)", 1));
    for step in &mut s.steps {
        step.before = s.problem.clone();
        step.after = s.problem.clone();
    }
    assert!(!verify(&s).passed());
    let mut s = solved("{taylor({(1+z)^a},{z},{0},{5})}");
    let Some(StepDetail::Calculations(rows)) = &mut s.steps.last_mut().unwrap().detail else {
        panic!()
    };
    rows[0].formula = Some(expr("{derivation_diff({z},{z})}"));
    rows[0].chain = vec![Expr::int(1)];
    assert!(!verify(&s).passed());
}

#[test]
fn rejects_zero_power_holes_before_polynomial_extraction() {
    for (valid, invalid) in [
        ("1/root2({n*(n+1)})", "1/root2({n*(n+1)*(n-100)^0})"),
        ("n/factorial({n+1})", "n/factorial({n+(n-100)^0})"),
        ("(x-2)^n/(n*3^n)", "((x-2)*(x-3)^0)^n/(n*3^n)"),
    ] {
        let mut s = solved(&series(valid, 1));
        s.problem = expr(&series(invalid, 1));
        assert!(solve(&s.problem, &Opts::new()).is_err());
        for step in &mut s.steps {
            step.before = s.problem.clone();
            step.after = s.problem.clone();
        }
        assert!(!verify(&s).passed());
    }
    let mut s = solved("{taylor({z+1},{z},{0},{5})}");
    s.problem = expr("{taylor({z+z^0},{z},{0},{5})}");
    assert!(solve(&s.problem, &Opts::new()).is_err());
    s.steps[0].before = s.problem.clone();
    s.steps[0].detail = None;
    assert!(!verify(&s).passed());
}

#[test]
fn geometric_power_intervals_cannot_certify_arbitrary_sums_or_verdicts() {
    let solution = solved(&series("x^n", 0));
    for verdict in [
        ConvergenceVerdict::Diverges,
        ConvergenceVerdict::ConvergesConditionally,
        ConvergenceVerdict::ConvergesAbsolutely,
    ] {
        let mut s = solution.clone();
        let Answer::Series(a) = &mut s.answer else {
            panic!()
        };
        if verdict == a.verdict {
            a.sum = Some(Expr::int(123));
        } else {
            a.verdict = verdict;
        }
        assert!(!verify(&s).passed());
    }
}

#[test]
fn legacy_ratio_test_cannot_hide_undefined_factorials() {
    for term in [
        "frac({factorial({n-2})},{3^n})",
        "frac({3^n},{factorial({n-2})})",
    ] {
        let mut s = solved(&series(term, 2));
        let invalid = expr(&series(term, 1));
        assert!(solve(&invalid, &Opts::new()).is_err());
        s.problem = invalid;
        for step in &mut s.steps {
            step.before = s.problem.clone();
            step.after = s.problem.clone();
            step.detail = None;
        }
        assert!(!verify(&s).passed());
    }
    for arg in ["100-n", "n/2"] {
        let term = format!("factorial({{{arg}}})/3^n");
        assert!(solve(&expr(&series(&term, 2)), &Opts::new()).is_err());
    }
}

#[test]
fn ordinary_factorial_ratio_keeps_the_limit_subproof() {
    let s = solved(&series("frac({2^n},{factorial({n})})", 1));
    assert!(
        matches!(&s.steps[0].detail,Some(StepDetail::SubProof(proof))
        if proof.role == math_core::ast::SubProofRole::SeriesTestLimit)
    );
}
