//! Regression coverage for power-log equations (`x^{P(log_B(x))} = c*x^r`)
//! and variable-base / polynomial logarithmic substitutions (`t = log_B(x)`).
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Completeness, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::canon::surd::QuadSurd;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for {proto}: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for {proto}: {e:?}"))
}

fn assert_proved_roots(proto: &str, expected: &[&str], require_complete: bool) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for {proto}: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for {proto}: {rep:?}\nsteps={:#?}\nanswer={:?}",
        sol.steps,
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: {proto}");
    let (roots, completeness) = match &sol.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => (
            roots.iter().map(|r| r.expr.clone()).collect::<Vec<_>>(),
            *completeness,
        ),
        other => match other.as_finite_real_roots() {
            Some(rs) => (rs, Completeness::Complete),
            None => panic!("expected RootSet for {proto}, got {:?}", sol.answer),
        },
    };
    if require_complete {
        assert_eq!(
            completeness,
            Completeness::Complete,
            "expected Complete for {proto}"
        );
    }
    assert_eq!(
        roots.len(),
        expected.len(),
        "root count mismatch for {proto}: got {roots:?}"
    );
    for exp_str in expected {
        let exp_surd = QuadSurd::try_from_expr(&parse_p(exp_str))
            .expect("expected surd")
            .expect("some surd");
        assert!(
            roots
                .iter()
                .any(|r| { QuadSurd::try_from_expr(r).ok().flatten().as_ref() == Some(&exp_surd) }),
            "missing expected root {exp_str} in {roots:?} for {proto}"
        );
    }
}

#[test]
fn power_log_equations_coverage() {
    assert_proved_roots(
        r"{x^frac({log({x},{10})+5},{3})=10^(5+log({x},{10}))}",
        &[r"{frac({1},{100000})}", r"{1000}"],
        true,
    );
    assert_proved_roots(
        r"{x^((log({x},{10}))^2-2*log({x},{10}))=1}",
        &[r"{1}", r"{100}"],
        true,
    );
    assert_proved_roots(
        r"{x^(log({x},{4})-2)=2^(3*(log({x},{4})-1))}",
        &[r"{2}", r"{64}"],
        true,
    );
    assert_proved_roots(
        r"{root2({x^log({root2({x})},{10})})=10}",
        &[r"{frac({1},{100})}", r"{100}"],
        true,
    );
    assert_proved_roots(
        r"{x^log({x},{10})=1000*x^2}",
        &[r"{frac({1},{10})}", r"{1000}"],
        true,
    );
    assert_proved_roots(
        r"{27*x^log({x},{27})=x^frac({10},{3})}",
        &[r"{3}", r"{19683}"],
        true,
    );
}

#[test]
fn variable_base_and_poly_log_coverage() {
    assert_proved_roots(
        r"{(log({x^2},{10}))^2=1}",
        &[
            r"{-root2({10})}",
            r"{-frac({root2({10})},{10})}",
            r"{frac({root2({10})},{10})}",
            r"{root2({10})}",
        ],
        true,
    );
    assert_proved_roots(
        r"{(log({10*x},{10}))^2+log({x},{10})=19}",
        &[r"{frac({1},{1000000})}", r"{1000}"],
        true,
    );
    assert_proved_roots(
        r"{log({9*x^2},{x})*(log({x},{3}))^2=4}",
        &[r"{frac({1},{9})}", r"{3}"],
        true,
    );
    assert_proved_roots(
        r"{log({9},{x})+log({729},{x^2})=10}",
        &[r"{root2({3})}"],
        true,
    );
    assert_proved_roots(
        r"{log({x},{2})+log({x},{4})+log({x},{8})=11}",
        &[r"{64}"],
        false,
    );
    assert_proved_roots(
        r"{2*log({27},{x})-3*log({x},{27})=1}",
        &[r"{frac({1},{27})}", r"{9}"],
        true,
    );
    assert_proved_roots(
        r"{log({x},{3})*log({x},{9})*log({x},{27})*log({x},{81})=frac({2},{3})}",
        &[r"{frac({1},{9})}", r"{9}"],
        true,
    );
    assert_proved_roots(
        r"{log({2},{x})+log({x},{2})=frac({5},{2})}",
        &[r"{root2({2})}", r"{4}"],
        true,
    );
}

#[test]
fn log_power_reduction_keeps_both_real_branches_when_the_equation_is_symmetric() {
    for input in [
        "{x^2=2^log({x^2},{4})}",
        "{x*x=2^log({x^2},{4})}",
        "{x^3=x*2^log({x^2},{4})}",
        "{root2({x^2})=2^log({x^2},{16})}",
    ] {
        assert_proved_roots(input, &["{-1}", "{1}"], true);
    }
    for input in [
        "{(x^2)^log({x^2},{2})=16}",
        "{(log({root2({x^2})},{2}))^2=1}",
    ] {
        assert_proved_roots(input, &["{-2}", "{-1/2}", "{1/2}", "{2}"], true);
    }
}

#[test]
fn log_power_reduction_does_not_mirror_one_sided_domains_or_opposite_signs() {
    for input in ["{x^2=2^log({x},{4})}", "{x=2^log({x^2},{16})}"] {
        assert_proved_roots(input, &["{1}"], true);
    }
}

#[test]
fn positive_products_reduce_to_quadratics_in_the_logarithm() {
    for source in [
        "{x^(2*log({x},{2}))=4}",
        "{4=2*x^log({x},{2})}",
        "{x^log({x},{0.5})=0.5}",
        "{x^log({x},{2})+2^((log({x},{2}))^2+1)=6}",
        "{root2({x^(4*log({x},{2}))})=4}",
        "{4=2^((log({x},{2}))^2)*x^log({x},{2})}",
        "{x^(2*log({x},{0.5}))=0.25}",
        "{x^(4*log({2*x},{4})-2)=4}",
        "{2*x^(2*log({x},{2}))+2^(2*(log({x},{2}))^2)=12}",
    ] {
        assert_proved_roots(source, &["{0.5}", "{2}"], true);
    }
}

#[test]
fn logarithmic_lifts_preserve_root_multiplicity() {
    for source in [
        "{x^(log({x},{2})-2)=0.5}",
        "{(x^log({2*x},{4}))^2=0.5*x^3}",
        "{(log({x},{2}))^2-2*log({x},{2})=-1}",
    ] {
        let mut sol =
            solve(&parse_p(source), &Opts::new()).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert!(verify(&sol).passed(), "{source}");
        let Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } = &mut sol.answer
        else {
            panic!("{source}: {:?}", sol.answer);
        };
        assert_eq!(roots.len(), 1);
        assert_eq!(roots[0].expr, Expr::int(2), "{source}");
        assert_eq!(roots[0].multiplicity, 2, "{source}");
        roots[0].multiplicity = 1;
        assert!(
            !verify(&sol).passed(),
            "accepted a simple root for {source}"
        );
    }
}

#[test]
fn irrational_logarithmic_coordinates_require_both_branches() {
    let source = "{x^(2*log({x},{2}))=8}";
    let mut sol = solve(&parse_p(source), &Opts::new()).expect("real power preimages");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert!(verify(&sol).passed());
    let Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    } = &mut sol.answer
    else {
        panic!("{source}: {:?}", sol.answer);
    };
    assert_eq!(roots.len(), 2);
    let mut signs = Vec::new();
    for root in &*roots {
        let Expr::Pow(base, t) = &root.expr else {
            panic!("{root:?}")
        };
        assert_eq!(**base, Expr::int(2));
        let exponent = QuadSurd::try_from_expr(t).unwrap().unwrap();
        let square = exponent.checked_mul(&exponent).unwrap();
        assert_eq!(
            Some(square),
            QuadSurd::try_from_expr(&parse_p("{1.5}")).unwrap()
        );
        signs.push(exponent.sign_real().unwrap());
        assert_eq!(root.multiplicity, 1);
    }
    assert_ne!(signs[0], signs[1]);
    roots[1] = roots[0].clone();
    assert!(!verify(&sol).passed(), "accepted a duplicate");
    let Answer::RootSet { roots, .. } = &mut sol.answer else {
        panic!("lost the root set");
    };
    roots.pop();
    assert!(!verify(&sol).passed(), "accepted an omission");
}

#[test]
fn an_empty_log_coordinate_requires_a_root_count() {
    let mut sol =
        solve(&parse_p("{x^(2*log({x},{2}))=0.5}"), &Opts::new()).expect("empty real set");
    assert_eq!(sol.confidence, Confidence::Proved);
    assert!(verify(&sol).passed());
    assert!(matches!(sol.answer, Answer::NoSolution { .. }));
    sol.problem = parse_p("{x^(2*log({x},{2}))=1}");
    assert!(!verify(&sol).passed());
}

#[test]
fn a_positive_domain_must_follow_from_the_original_log_argument() {
    // A positive fractional power on the right contributes a linear term.
    assert_proved_roots("{x^log({x},{4})=4*root2({x^3})}", &["{0.5}", "{16}"], true);
    // The vanished summand still rules out x < 0.
    assert_proved_roots("{x^2+0*log({x},{2})=1}", &["{1}"], true);
    // At x=1 both sides match after erasing an undefined zero power.
    let input = parse_p("{(log({x},{2}))^0*x^log({x},{2})=x}");
    if let Ok(sol) = solve(&input, &Opts::new()) {
        assert!(verify(&sol).passed());
        assert_eq!(sol.answer.as_finite_real_roots(), Some(vec![Expr::int(2)]));
    }
}
