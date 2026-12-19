//! Regular implicit graphs and exceptional solutions.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Completeness, Expr, Opts};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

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
