//! Regression coverage for generalized exponential substitution and common-base equations.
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
    let Answer::RootSet {
        roots,
        completeness,
    } = sol.answer
    else {
        panic!("expected RootSet for {proto}, got {:?}", sol.answer);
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
            roots.iter().any(|r| {
                QuadSurd::try_from_expr(&r.expr).ok().flatten().as_ref() == Some(&exp_surd)
            }),
            "missing expected root {exp_str} in {roots:?} for {proto}"
        );
    }
}

#[test]
fn exp_subst_common_base_and_poly_coverage() {
    // Common-base with radical and log exponents.
    assert_proved_roots(r"{4^root2({x+1})=64*2^root2({x+1})}", &[r"{35}"], true);
    assert_proved_roots(
        r"{root2({2^x*root({3},{4^x})*(frac({1},{8}))^frac({1},{x})})=4*root({3},{2})}",
        &[
            r"{frac({7-root2({94})},{5})}",
            r"{frac({7+root2({94})},{5})}",
        ],
        true,
    );
    assert_proved_roots(r"{2^log({x^2},{3})*5^log({x},{3})=400}", &[r"{9}"], false);

    // Homogeneous and polynomial substitutions in B^{u(x)}.
    assert_proved_roots(
        r"{10^frac({2},{x})+25^frac({1},{x})=frac({17},{4})*50^frac({1},{x})}",
        &[r"{-frac({1},{2})}", r"{frac({1},{2})}"],
        true,
    );
    assert_proved_roots(
        r"{9^(x^2-1)-36*3^(x^2-3)+3=0}",
        &[r"{-root2({2})}", r"{-1}", r"{1}", r"{root2({2})}"],
        true,
    );
    assert_proved_roots(r"{9^root2({x-5})-27=6*3^root2({x-5})}", &[r"{9}"], true);
    assert_proved_roots(
        r"{17*2^root2({x^2-8*x})-8=2*4^root2({x^2-8*x})}",
        &[r"{-1}", r"{9}"],
        true,
    );
    assert_proved_roots(
        r"{frac({2^x+10},{4})=frac({9},{2^(x-2)})}",
        &[r"{3}"],
        false,
    );
    assert_proved_roots(r"{10^(1+x^2)-10^(1-x^2)=99}", &[r"{-1}", r"{1}"], true);
    assert_proved_roots(
        r"{frac({3^root2({-12*x})+3},{4})=3^root2({-3*x})}",
        &[r"{0}", r"{-frac({1},{3})}"],
        true,
    );
}
