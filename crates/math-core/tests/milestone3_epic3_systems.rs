//! Exhaustive systems and rank-deficient solution families.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Opts, SymbolId};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[test]
fn symbolic_rank_includes_singular_families() -> Result<(), &'static str> {
    for (text, vars, ranks) in [
        ("{system({a^2*x=a*b},{a*b*x=b^2})}", vec!["x"], vec![0, 1]),
        (
            "{system({2a*x-3b*y=0},{3a*x-6b*y=a*b})}",
            vec!["x", "y"],
            vec![0, 1, 2],
        ),
        (
            "{system({a*x+b*y=a*d},{b*x+c*y=b*d})}",
            vec!["x", "y"],
            vec![0, 1, 2],
        ),
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let opts = Opts::new().with_system_vars(vars.iter().map(|&v| SymbolId::new(v)).collect());
        let mut s = solve(&e, &opts).unwrap();
        assert!(verify(&s).passed() && s.domain.constraints.is_empty());
        let Answer::Conditional { branches } = &mut s.answer else {
            return Err("missing singular cases");
        };
        for rank in ranks {
            assert!(branches.iter().any(|b|matches!(&*b.answer,Answer::SystemSolution{assignments,..} if assignments.len()==rank)));
        }
        if vars.len() == 1 {
            assert!(
                branches
                    .iter()
                    .any(|b| matches!(*b.answer, Answer::NoSolution { .. }))
            );
        }
        let free = branches
            .iter_mut()
            .find_map(|b| match &mut *b.answer {
                Answer::SystemSolution { free_vars, .. } if !free_vars.is_empty() => {
                    Some(free_vars)
                }
                _ => None,
            })
            .unwrap();
        free.pop();
        assert!(!verify(&s).passed());
    }
    Ok(())
}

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
