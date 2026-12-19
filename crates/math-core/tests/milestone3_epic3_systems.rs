//! Exhaustive systems and rank-deficient solution families.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Opts, SymbolId};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[test]
fn parametric_intersections_cover_equality() -> Result<(), &'static str> {
    for (text, nonempty) in [
        ("{system({x<3},{x>a})}", 1),
        ("{system({x<=5},{x>=a})}", 2),
        ("{system({3-7x<3x-7},{1+2x<a+x})}", 1),
        ("{system({3(a-5x)<1+x},{2-frac({x},{2})>3+5(x-a)})}", 1),
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&e, &Opts::new().with_target_var(SymbolId::new("x"))).unwrap();
        assert!(verify(&s).passed());
        let Answer::Conditional { branches } = &mut s.answer else {
            return Err("missing partition");
        };
        assert_eq!(
            branches
                .iter()
                .filter(|b| matches!(*b.answer, Answer::IntervalSet { .. }))
                .count(),
            nonempty
        );
        branches.pop();
        assert!(!verify(&s).passed());
    }
    Ok(())
}
