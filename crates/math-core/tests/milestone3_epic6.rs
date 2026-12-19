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
