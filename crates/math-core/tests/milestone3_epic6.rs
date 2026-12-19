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
