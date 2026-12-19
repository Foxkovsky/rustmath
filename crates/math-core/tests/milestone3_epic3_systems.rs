//! Exhaustive systems and rank-deficient solution families.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Opts, SymbolId};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[test]
fn symbolic_graph_rejects_cancelled_free_pole() -> Result<(), &'static str> {
    use math_core::ast::Expr;
    let e = to_expr_for_solve(&parse_protocol("{system({2a*x-3b*y=0},{3a*x-6b*y=a*b})}").unwrap())
        .unwrap();
    let opts = Opts::new().with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let mut s = solve(&e, &opts).unwrap();
    let Answer::Conditional { branches } = &mut s.answer else {
        return Err("partition");
    };
    for branch in branches {
        if let Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } = &mut *branch.answer
            && free_vars.len() == 1
        {
            let value = assignments.values_mut().next().unwrap();
            *value = Expr::mul(vec![
                Expr::int(0),
                Expr::pow(Expr::Symbol(free_vars[0].clone()), Expr::int(-1)),
            ]);
            assert!(!verify(&s).passed());
            return Ok(());
        }
    }
    Err("rank one")
}

#[test]
fn rational_rank_and_trig_poles() {
    for (text, expected) in [
        ("{system({2x-y+z=-2},{x+2y+3z=-1},{x-3y-2z=3})}", None),
        ("{system({x+2y-4z=1},{2x+y-5z=-1},{x-y-z=-2})}", Some(1)),
        ("{system({x+y=1},{z+w=2},{2x+2y=2},{3z+3w=6})}", Some(2)),
        ("{system({x+y=1},{z+w=2},{x+z=1},{3z+3w=6})}", Some(1)),
        ("{system({x+y=1},{z+w=2},{x+z=1},{3z+3w=7})}", None),
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(
            &e,
            &Opts::new().with_system_vars(e.free_symbols().into_iter().collect()),
        )
        .unwrap();
        assert!(verify(&s).passed());
        if let Answer::SystemSolution { free_vars, .. } = &mut s.answer {
            assert_eq!(Some(free_vars.len()), expected);
            free_vars.pop();
            assert!(!verify(&s).passed());
        } else {
            assert!(expected.is_none() && matches!(s.answer, Answer::NoSolution { .. }));
        }
    }
    for text in [
        "{system({x cos({α})-y sin({α})=cos({β})},{x sin({α})+y cos({α})=sin({β})})}",
        "{system({x tan({α})+y=sin({α+β})},{x-y tan({α})=cos({α+β})})}",
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(
            &e,
            &Opts::new().with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]),
        )
        .unwrap();
        assert!(verify(&s).passed());
        if text.contains("tan") {
            s.domain.constraints.clear();
            assert!(!verify(&s).passed());
        }
    }
}

#[test]
fn exact_field_rank_and_nullspace() {
    for (text, complex, nullity) in [
        (
            r"{system({\i*z_1+z_2=\i},{(\i+1)*z_1+(1-\i)*z_2=1+\i})}",
            true,
            Some(1),
        ),
        (
            r"{system({\i*z_1+z_2=\i},{(\i+1)*z_1+(1-\i)*z_2=2+\i})}",
            true,
            None,
        ),
        (r"{system({\i*x+y=1},{x+\i*y=2})}", true, Some(0)),
        (
            r"{system({\i*x+y+z=1},{x+\i*y=2},{2x+2\i*y=4})}",
            true,
            Some(1),
        ),
        (
            "{system({x-root2({3})*y=1},{root2({3})*x-3y=root2({3})})}",
            false,
            Some(1),
        ),
        (
            "{system({root2({5})*x-5y=root2({5})},{x-root2({5})*y=5})}",
            false,
            None,
        ),
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let opts = Opts::new()
            .with_allow_complex(complex)
            .with_system_vars(e.free_symbols().into_iter().collect());
        let mut s = solve(&e, &opts).unwrap();
        assert!(verify(&s).passed());
        if let Answer::SystemSolution {
            free_vars,
            assignments,
            ..
        } = &mut s.answer
        {
            assert_eq!(Some(free_vars.len()), nullity);
            if text.contains("z_1") {
                assert_eq!(free_vars, &[SymbolId::new("z_1")]);
            }
            *assignments.values_mut().next().unwrap() = math_core::ast::Expr::int(42);
            assert!(!verify(&s).passed());
        } else {
            assert!(nullity.is_none() && matches!(s.answer, Answer::NoSolution { .. }));
        }
    }
}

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
