//! Regression tests for parametric and classical textbook elementary integrals
//! across Demidovich, Schaum's Calculus, and Skanavi.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

const CASES: &[(&str, &str)] = &[
    ("dem_6_49", "{integral({frac({1},{a+b*x})},{x})}"),
    ("dem_6_54", "{integral({cos({a*x+b})},{x})}"),
    ("dem_6_68", "{integral({frac({1},{a^2+b^2*x^2})},{x})}"),
    (
        "dem_6_102",
        "{integral({frac({1},{sin({frac({x},{root2({2})})})})},{x})}",
    ),
    (
        "dem_6_109",
        "{integral({frac({1},{cot({root2({3})*x})})},{x})}",
    ),
    ("dem_6_110", "{integral({tanh({a*x})},{x})}"),
    ("dem_6_111", "{integral({tan({a*x+b})^2},{x})}"),
    (
        "dem_6_114",
        "{integral({frac({1},{x*root2({1-x^3})})},{x})}",
    ),
    ("dem_6_137", r"{integral({\e^(acos({x}))},{x})}"),
    ("dem_6_138", "{integral({ln({x+root2({1+x^2})})},{x})}"),
    ("dem_6_148", r"{integral({frac({cos({x})^2},{\e^x})},{x})}"),
    ("dem_6_157", "{integral({root2({a^2-x^2})},{x})}"),
    ("dem_6_173", "{integral({frac({1},{x^4+1})},{x})}"),
    ("dem_6_174", "{integral({frac({x-1},{(x^2+1)^3})},{x})}"),
    ("dem_6_176", "{integral({frac({1},{(x-a)*(x-b)})},{x})}"),
    ("dem_6_182", "{integral({frac({1},{x^4+a^2*x^2})},{x})}"),
    ("dem_6_183", "{integral({frac({1},{x^4-a^4})},{x})}"),
    ("dem_6_185", "{integral({frac({1},{x*(x^6+1)^2})},{x})}"),
    ("dem_6_235", "{integral({root2({cosh({x})+1})},{x})}"),
    (
        "dem_6_240",
        "{integral({frac({1},{root2({x})-root({3},{x})})},{x})}",
    ),
    (
        "dem_6_243",
        "{integral({frac({1},{(x-1)*root({4},{x^3})})},{x})}",
    ),
    (
        "dem_6_244",
        "{integral({frac({1},{(root({3},{x})+4)*root2({x})})},{x})}",
    ),
    (
        "dem_6_249",
        "{integral({frac({x^3},{root2({a^2-x^2})})},{x})}",
    ),
    (
        "dem_6_267",
        "{integral({frac({x^2},{root2({x^2-a^2})})},{x})}",
    ),
    ("dem_6_308", r"{integral({\e^(asin({x}))},{x})}"),
    ("sch_19_2", "{integral({x^r},{x})}"),
    ("sch_19_81", "{integral({frac({1},{1+cos({x})})},{x})}"),
    ("sch_23_68", "{integral({frac({x},{(a*x+b)^2})},{x})}"),
    (
        "sch_23_69",
        "{integral({frac({1},{sin({a*x})*cos({a*x})})},{x})}",
    ),
    ("sch_24_23", r"{integral({\e^(a*x)},{x})}"),
    ("sch_24_25", r"{integral({x^\pi},{x})}"),
    ("sch_24_111", "{integral({frac({1},{sinh({x})})},{x})}"),
    ("sch_28_48", "{integral({frac({x^2},{(a^2+x^2)^2})},{x})}"),
    ("sch_28_55", "{integral({x^n*ln({x})},{x})}"),
    ("sch_29_1", "{integral({cos({a*x})^2},{x})}"),
    ("sch_29_2", "{integral({sin({a*x})^2},{x})}"),
    (
        "sch_29_14",
        r"{integral({sin({\pi*x})*cos({3*\pi*x})},{x})}",
    ),
    (
        "sch_29_41",
        "{integral({frac({root2({a^2-x^2})},{x})},{x})}",
    ),
    (
        "sch_30_30",
        "{integral({frac({1},{root({3},{x})+root2({x})})},{x})}",
    ),
    (
        "sch_30_33",
        "{integral({frac({x^(frac({2},{3}))},{x+1})},{x})}",
    ),
    ("sk_11_226", "{integral({abs({x})},{x})}"),
    (
        "sk_11_254",
        r"{integral_def({frac({\pi},{6})},{frac({\pi},{4})},{frac({1},{tan({x})+cot({x})})},{x})}",
    ),
    (
        "sk_11_259",
        "{integral_def({-1},{15},{frac({1},{root2({x+10})-root2({x+1})})},{x})}",
    ),
    (
        "sk_11_263",
        r"{integral_def({-2},{2},{10^(frac({x},{4}))-sin({\pi*x})},{x})}",
    ),
];

#[test]
fn parametric_and_elementary_textbook_integrals_prove() {
    let mut fails = Vec::new();
    for &(id, proto) in CASES {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(mut sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    fails.push(format!("{id}: VERIFY failed {rep:?}"));
                } else if sol.confidence != Confidence::Proved {
                    fails.push(format!("{id}: expected Proved, got {:?}", sol.confidence));
                } else if let Answer::Antiderivative {
                    expr: ref prim,
                    var: ref v,
                    ..
                } = sol.answer
                {
                    let wrong = Expr::add(vec![prim.clone(), Expr::Symbol(v.clone())]);
                    if let Some(last) = sol.steps.last_mut() {
                        last.after = wrong.clone();
                    }
                    sol.answer = Answer::Antiderivative {
                        expr: wrong,
                        var: v.clone(),
                        constant: math_core::ast::SymbolId::new("C"),
                    };
                    if verify(&sol).passed() {
                        fails.push(format!("{id}: forged antiderivative accepted!"));
                    }
                }
            }
            Err(e) => fails.push(format!("{id}: SOLVE failed {e:?}")),
        }
    }
    assert!(
        fails.is_empty(),
        "Stage 2D integral failures ({}/{}):\n{}",
        fails.len(),
        CASES.len(),
        fails.join("\n")
    );
}
