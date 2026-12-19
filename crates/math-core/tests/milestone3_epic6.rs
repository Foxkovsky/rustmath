//! Exact integrals and interval restrictions.
#![allow(clippy::unwrap_used)]
use math_core::{Answer, Confidence, Expr, Opts, parse_protocol, solve, to_expr_for_solve, verify};
fn expr(s: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(s).unwrap()).unwrap()
}
fn result(s: &str, o: &Opts) -> Expr {
    let mut sol = solve(&expr(s), o).unwrap();
    assert!(
        verify(&sol).passed() && sol.confidence == Confidence::Proved,
        "{s} {:?}",
        sol.confidence
    );
    let answer = std::mem::replace(&mut sol.answer, Answer::Expr(Expr::int(42)));
    assert!(!verify(&sol).passed());
    match answer {
        Answer::Expr(e) => e,
        _ => unreachable!(),
    }
}
#[test]
fn evaluated_derivatives() {
    for (body, point, target) in [
        ("root2({x^2+3})+frac({2x},{x+1})", 1, "{1}"),
        ("frac({x^2-2},{x^2+2})", 2, "{frac({4},{9})}"),
    ] {
        let s = format!(
            "{{function({{eval_at}},{{derivation_diff({{x}},{{{body}}})}},{{x}},{{{point}}})}}"
        );
        assert_eq!(
            result(&s, &Opts::new()),
            math_core::canon::canon(&expr(target)).unwrap()
        );
    }
    for (body, var) in [("x^2", "y"), ("abs({x})", "x"), ("frac({1},{x})", "x")] {
        let s = format!(
            "{{function({{eval_at}},{{derivation_diff({{x}},{{{body}}})}},{{{var}}},{{0}})}}"
        );
        assert!(solve(&expr(&s), &Opts::new()).is_err());
    }
}
#[test]
fn radical_limits() {
    for (s, target) in [
        (
            r"{lim({x},{\infty},{frac({3x+1},{5x+root({3},{x})})})}",
            r"{frac({3},{5})}",
        ),
        (
            r"{lim_right({x},{1},{frac({root2({x+root2({x-1})})-1},{root2({x^2-1})})})}",
            r"{frac({1},{2*root2({2})})}",
        ),
        (r"{lim({x},{0},{frac({root({1},{x+1})-1},{x})})}", "{1}"),
        (
            r"{lim({x},{1},{frac({root({3},{x})-1},{root({2},{x})-1})})}",
            r"{frac({2},{3})}",
        ),
    ] {
        assert_eq!(
            math_core::canon::canon(&result(s, &Opts::new())).unwrap(),
            math_core::canon::canon(&expr(target)).unwrap()
        );
    }
    for s in [
        r"{lim({x},{0},{frac({root({n},{x+1})-1},{x})})}",
        r"{lim({x},{1},{frac({root({n},{x})-1},{root({m},{x})-1})})}",
    ] {
        assert!(matches!(
            solve(&expr(s), &Opts::new()),
            Err(math_core::Unsupported::NeedsAssumption { .. })
        ));
    }
    assert!(
        solve(
            &expr(r"{lim({x},{1},{frac({root2({x+root2({x-1})})-1},{root2({x^2-1})})})}"),
            &Opts::new()
        )
        .is_err()
    );
}
#[test]
fn complex_sequences() {
    let c = Opts::new().with_allow_complex(true);
    for (s, target) in [
        (
            r"{lim({n},{\infty},{2-\i+frac({1},{n})*(1+\i)})}",
            r"{2-\i}",
        ),
        (r"{lim({n},{\infty},{frac({1-\i*n},{1+\i*n})})}", r"{-1}"),
        (
            r"{lim({n},{\infty},{frac({5n},{3n+2})*frac({\i*n^2},{n^2+n-4\i})})}",
            r"{frac({5},{3})*\i}",
        ),
        (
            r"{lim({n},{\infty},{frac({(n+2\i)*(3+7\i*n)},{(2-\i)*n^2+1})})}",
            r"{frac({-7},{5})+frac({14},{5})*\i}",
        ),
        (
            r"{lim({n},{\infty},{frac({1},{n})*\e^(\i*n*frac({\pi},{4}))})}",
            "{0}",
        ),
    ] {
        assert_eq!(
            math_core::canon::canon(&result(s, &c)).unwrap(),
            math_core::canon::canon(&expr(target)).unwrap()
        );
        assert!(solve(&expr(s), &Opts::new()).is_err());
        let mut wrong = solve(&expr(s), &c).unwrap();
        wrong.domain.base_set = math_core::BaseSet::Real;
        assert!(!verify(&wrong).passed());
    }
    let mut s = solve(&expr(r"{lim({n},{\infty},{(2\i)^n})}"), &c).unwrap();
    assert!(matches!(s.answer, Answer::Diverges { .. }) && verify(&s).passed());
    s.steps[0].after = Expr::int(0);
    assert!(!verify(&s).passed());
}
#[test]
fn proper_substitutions() {
    for (s, target) in [
        (
            r"{integral_def({0},{1},{frac({x^2},{1+x^6})},{x})}",
            r"{frac({\pi},{12})}",
        ),
        (
            r"{integral_def({1},{2},{frac({\e^(frac({1},{x^2}))},{x^3})},{x})}",
            r"{frac({\e-\e^(frac({1},{4}))},{2})}",
        ),
        (
            r"{integral_def({ln({3})},{ln({8})},{frac({1},{root2({\e^x+1})})},{x})}",
            r"{ln({frac({3},{2})})}",
        ),
        (
            r"{integral_def({0},{frac({\pi},{4})},{frac({1},{1+2*(sin({x}))^2})},{x})}",
            r"{frac({\pi},{3*root2({3})})}",
        ),
        (
            r"{integral_def({frac({2},{root2({3})})},{2},{frac({1},{x*root2({x^2-1})})},{x})}",
            r"{frac({\pi},{6})}",
        ),
        (
            r"{integral_def({-2},{0},{frac({1},{root2({x+3})+root2({(x+3)^3})})},{x})}",
            r"{frac({\pi},{6})}",
        ),
        (
            r"{integral_def({frac({root2({3})},{3})},{root2({3})},{frac({1},{root2({(1+x^2)^3})})},{x})}",
            r"{frac({root2({3})-1},{2})}",
        ),
    ] {
        let value = result(s, &Opts::new());
        assert_eq!(
            math_core::canon::canon_expand(&value).unwrap(),
            math_core::canon::canon_expand(&expr(target)).unwrap(),
            "{s}"
        );
    }
    assert!(
        solve(
            &expr(r"{integral_def({-1},{2},{frac({\e^(frac({1},{x^2}))},{x^3})},{x})}"),
            &Opts::new()
        )
        .is_err()
    );
}
#[test]
fn radical_areas() {
    let area = Opts::new().with_area_mode(true);
    for s in [
        "{integral_def({0},{2},{root2({4x+1})},{x})}",
        "{integral_def({1},{8},{frac({1},{root({3},{x})})},{x})}",
    ] {
        assert_eq!(result(s, &area), result(s, &Opts::new()));
    }
    let crossing = "{integral_def({-1},{1},{x},{x})}";
    assert_eq!(result(crossing, &area), Expr::int(1));
    assert_eq!(result(crossing, &Opts::new()), Expr::int(0));
}
