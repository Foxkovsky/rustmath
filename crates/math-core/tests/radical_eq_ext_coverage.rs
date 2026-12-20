//! Coverage tests for extended radical equations: two-sqrt with coefficients,
//! product-sqrt, quartic-quadratic, two cube roots, fractional powers, and single-abs radicals.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, SymbolId, to_expr};
use math_core::canon::canon;
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

fn assert_proved_roots(proto: &str, expected: &[&str]) {
    let expr = parse_p(proto);
    let sol = solve(&expr, &Opts::new().with_target_var(SymbolId::new("x")))
        .unwrap_or_else(|e| panic!("solve failed for `{proto}`: {e:?}"));
    let rep = verify(&sol);
    assert!(
        rep.passed(),
        "verify failed for `{proto}`: {rep:?}\nsteps={:#?}\nanswer={:?}",
        sol.steps,
        sol.answer
    );
    assert_eq!(sol.confidence, Confidence::Proved, "not proved: `{proto}`");
    let Answer::RootSet { roots, .. } = sol.answer else {
        panic!("expected RootSet for `{proto}`, got {:?}", sol.answer);
    };
    let mut got: Vec<String> = roots
        .iter()
        .map(|r| format!("{}", canon(&r.expr).unwrap()))
        .collect();
    got.sort();
    let mut exp: Vec<String> = expected
        .iter()
        .map(|s| format!("{}", canon(&parse_p(s)).unwrap()))
        .collect();
    exp.sort();
    assert_eq!(got, exp, "root mismatch for `{proto}`");
}

#[test]
fn radical_two_sqrt_and_product_sqrt_cases() {
    assert_proved_roots(r"{2*root2({x})+root2({x-3})=5}", &["{4}"]);
    assert_proved_roots(r"{root2({7+3*x})-root2({5-4*x})+1=0}", &["{-1}"]);
    assert_proved_roots(r"{root2({x+5})+root2({x})=5}", &["{4}"]);
    assert_proved_roots(r"{(2-x)*root2({x^2-x-20})=12-6*x}", &["{-7}", "{8}"]);
    assert_proved_roots(r"{(x+1)*root2({x^2-x-6})=6*x+6}", &["{-6}", "{7}"]);
}

#[test]
fn radical_quartic_quad_and_two_cbrt_cases() {
    assert_proved_roots(r"{root2({2-x})-20=root({4},{2-x})}", &["{-623}"]);
    assert_proved_roots(
        r"{root2({5+2*x})=10-3*root({4},{5+2*x})}",
        &["{frac({11},{2})}"],
    );
    assert_proved_roots(r"{3*root2({x})=7-4*root({28},{x^7})}", &["{1}"]);
    assert_proved_roots(r"{5*root2({x+1})=6-root({12},{x^3+3*x^2+3*x+1})}", &["{0}"]);
    assert_proved_roots(r"{root({3},{2*x-1})+root({3},{x+7})=3}", &["{1}"]);
    assert_proved_roots(r"{root({3},{3-5*x})-root({3},{x+1})=2}", &["{-1}"]);
}

#[test]
fn radical_with_abs_and_fractional_powers() {
    assert_proved_roots(r"{root2({abs({x-3})+2})=3}", &["{-4}", "{10}"]);
    assert_proved_roots(
        r"{root2({5-abs({1-x^2})})=2}",
        &["{0}", "{root2({2})}", "{-root2({2})}"],
    );
    assert_proved_roots(r"{root2({5+abs({x-2})})=1-x}", &["{-2}"]);
    assert_proved_roots(r"{root2({3-abs({x+3})})=x+2}", &["{-1}"]);
    assert_proved_roots(r"{root2({14+abs({x})})=root2({x^2-16})}", &["{-6}", "{6}"]);
    assert_proved_roots(r"{root2({3*abs({x})+3})=root2({x^2-25})}", &["{-7}", "{7}"]);
    assert_proved_roots(r"{abs({x-7})=2*root2({2*x-8})-3}", &["{6}", "{12}"]);
    assert_proved_roots(r"{(3*x^2+13*abs({x}))^(frac({3},{4}))=8}", &["{-1}", "{1}"]);
    assert_proved_roots(r"{(x+2)^(frac({3},{2}))+x=10}", &["{2}"]);
}
