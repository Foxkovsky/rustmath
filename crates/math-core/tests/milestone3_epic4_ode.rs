//! Regular implicit graphs and exceptional solutions.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Completeness, Expr, Opts};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

#[test]
fn exponential_isolation_uses_the_positive_log_argument() {
    let e = to_expr_for_solve(&parse_protocol(r"{(1+x) \e^(3y)*derivation_prime({y})=1}").unwrap())
        .unwrap();
    let mut s = solve(&e, &Opts::new()).unwrap();
    assert_eq!(s.confidence, math_core::Confidence::Proved);
    s.domain
        .constraints
        .retain(|c| !matches!(c, math_core::Constraint::Positive(_)));
    assert!(!verify(&s).passed());
}
#[test]
fn complete_second_order_requires_independent_modes() -> Result<(), &'static str> {
    for text in [
        r"{derivation2_prime({y})+4y=(cos({x}))^2}",
        r"{derivation2_prime({y})-4*derivation_prime({y})+13y=\e^(2x) (x^2 cos({3x})-x sin({3x}))}",
        r"{derivation2_prime({y})-2*derivation_prime({y})+y=frac({\e^x},{root2({4-x^2})})}",
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&e, &Opts::new()).unwrap();
        assert!(verify(&s).passed() && s.steps.len() >= 3, "{text}");
        let mut forged = s.clone();
        if text.contains("root2") {
            forged.domain.constraints.clear();
        } else {
            use math_core::ast::{Obligation, OdeStepKind};
            let Some(y_p) = forged
                .steps
                .iter_mut()
                .find_map(|step| match &mut step.obligation {
                    Obligation::OdeStep {
                        kind: OdeStepKind::Superposition { y_p, .. },
                        ..
                    } => Some(y_p),
                    _ => None,
                })
            else {
                return Err("missing superposition");
            };
            *y_p = Expr::int(0);
        }
        assert!(!verify(&forged).passed());
        let Answer::Ode(ode) = &mut s.answer else {
            return Err("not an ODE");
        };
        assert_eq!(ode.completeness, Completeness::Complete);
        ode.constants[1] = ode.constants[0].clone();
        assert!(!verify(&s).passed());
    }
    Ok(())
}
#[test]
fn square_root_quotient_preserves_both_sign_components() -> Result<(), &'static str> {
    let e = to_expr_for_solve(
        &parse_protocol("{derivation_prime({y})=root2({frac({1-y^2},{1-x^2})})}").unwrap(),
    )
    .unwrap();
    let mut s = solve(&e, &Opts::new()).unwrap();
    assert!(verify(&s).passed());
    let Answer::Ode(ode) = &mut s.answer else {
        return Err("not an ODE");
    };
    assert_eq!(ode.singular_solutions, [Expr::int(-1), Expr::int(1)]);
    assert_eq!(ode.completeness, Completeness::SoundOnly);
    ode.singular_solutions.pop();
    assert!(!verify(&s).passed());
    Ok(())
}
#[test]
fn cubic_substitutions_keep_exceptional_graphs() -> Result<(), &'static str> {
    for text in [
        "{derivation_prime({y})=frac({4x^6-y^6},{3x^4*y^2})}",
        "{derivation_prime({y})=(frac({y},{x}))^(frac({1},{3}))}",
        "{derivation_prime({y})=root({3},{(4x-y+1)^2})}",
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&e, &Opts::new()).unwrap();
        assert!(verify(&s).passed());
        let Answer::Ode(ode) = &mut s.answer else {
            return Err("not an ODE");
        };
        assert_eq!(ode.completeness, Completeness::SoundOnly);
        assert!(ode.singular_solutions.pop().is_some());
        assert!(!verify(&s).passed());
    }
    Ok(())
}
#[test]
fn periodic_equilibria_remain_in_zero_level() -> Result<(), &'static str> {
    for text in [
        "{x*derivation_prime({y})=y+x*tan({frac({y},{x})})}",
        "{derivation_prime({y})=sin({y-x-1})}",
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&e, &Opts::new()).unwrap();
        assert!(verify(&s).passed());
        let Answer::Ode(ode) = &mut s.answer else {
            return Err("not an ODE");
        };
        assert_eq!(ode.completeness, Completeness::SoundOnly);
        assert!(!ode.relation.to_string().contains("ln"));
        s.domain.constraints.clear();
        assert!(!verify(&s).passed());
    }
    Ok(())
}
#[test]
fn regular_separations() -> Result<(), &'static str> {
    for text in [
        "{derivation_prime({y})+frac({x sin({x})},{y cos({y})})=0}",
        "{y*derivation_prime({y})-(1+y^2)*x^2=0}",
        "{x*(1+y^2)+y*(1-x^2)*derivation_prime({y})=0}",
        "{derivation_prime({y})=1+y+x^2+y*x^2}",
        "{derivation_prime({y})=frac({x+root2({x})},{y-root2({y})})}",
        "{tan({x})*derivation_prime({y})+y=sec({x})}",
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&e, &Opts::new()).unwrap();
        assert!(verify(&s).passed(), "{text}");
        let Answer::Ode(ode) = &mut s.answer else {
            return Err("not an ODE");
        };
        assert_eq!(ode.completeness, Completeness::SoundOnly);
        if text.contains("y*x^2}") {
            assert!(ode.singular_solutions.contains(&Expr::int(-1)));
            ode.singular_solutions.clear();
            assert!(!verify(&s).passed());
            continue;
        }
        ode.completeness = Completeness::Complete;
        assert!(!verify(&s).passed(), "{text}");
    }
    Ok(())
}

#[test]
fn potential_is_nonconstant_and_keeps_exceptional_graphs() -> Result<(), &'static str> {
    for (text, exceptional) in [
        (
            "{(cos({y})+y cos({x}))+(sin({x})-x sin({y}))*derivation_prime({y})=0}",
            false,
        ),
        (
            r"{2 \e^x tan({y})+(1+\e^x)*(sec({y}))^2*derivation_prime({y})=0}",
            false,
        ),
        ("{-2x*y+(x^2+y^2)*derivation_prime({y})=0}", true),
    ] {
        let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
        let mut s = solve(&e, &Opts::new()).unwrap();
        assert!(verify(&s).passed());
        if text.contains("tan") {
            assert_eq!(s.domain.constraints.len(), 1);
            let mut lost = s.clone();
            lost.domain.constraints.clear();
            assert!(!verify(&lost).passed());
        }
        let Answer::Ode(ode) = &mut s.answer else {
            return Err("not an ODE");
        };
        assert_eq!(ode.completeness, Completeness::SoundOnly);
        if exceptional {
            assert_eq!(ode.singular_solutions, [Expr::int(0)]);
            ode.singular_solutions.clear();
        } else {
            let Expr::Rel(_, lhs, _) = &mut ode.relation else {
                return Err("relation");
            };
            **lhs = Expr::int(0);
            s.steps.last_mut().unwrap().after = ode.relation.clone();
        }
        assert!(!verify(&s).passed());
    }
    Ok(())
}
