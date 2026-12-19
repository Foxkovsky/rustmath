#![allow(clippy::unwrap_used, clippy::panic)]

use math_core::ast::{AnalysisMode, Answer, Confidence, Expr, Opts};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[test]
fn square_root_reductions_keep_absolute_values_and_poles() {
    for text in [
        "{frac({root2({(x+2)^2-8x})},{root2({x})-2 root2({x})})}",
        "{frac({1},{root2({x^2+4x+4})})+abs({x-2})}",
    ] {
        let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&input, &Opts::new()).unwrap();
        assert!(verify(&s).passed());
        assert!(matches!(&s.answer, Answer::Expr(e) if e.to_string().contains("abs(")));
        s.domain.constraints.clear();
        assert!(!verify(&s).passed());
    }
}

#[test]
fn even_powers_preserve_corners_and_intercepts() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    for (text, left, zero) in [
        (
            "{y=root({4},{(x^2+2x+1)^2})+root({4},{(x^2-2x+1)^2})}",
            -1,
            None,
        ),
        (
            "{y=root({6},{(x^3-3x^2+3x-1)^2})-root({6},{(x^2+6x+9)^3})}",
            -3,
            Some(-1),
        ),
        ("{y=abs({x-1})-abs({x+5})}", -5, Some(-2)),
    ] {
        let input = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&input, &opts).unwrap();
        assert_eq!(s.confidence, Confidence::Proved);
        assert!(verify(&s).passed());
        let Answer::FunctionAnalysis(a) = &mut s.answer else {
            panic!()
        };
        assert_eq!(a.critical_points, [Expr::int(left), Expr::int(1)]);
        assert_eq!(
            a.x_intercepts,
            zero.into_iter().map(Expr::int).collect::<Vec<_>>()
        );
        a.critical_points.pop();
        assert!(!verify(&s).passed());
    }
}
