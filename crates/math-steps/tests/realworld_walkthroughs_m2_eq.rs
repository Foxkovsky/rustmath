//! Golden RU/EN didactic walkthroughs for representative M2 equation domains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::Locale;

#[test]
fn reductions_show_the_intermediate_equations() {
    for (input, links) in [
        (
            "{2^(x+1)=16}",
            &["Equate the exponents", "Check the candidates"][..],
        ),
        (
            "{log({x-1},{2})+log({x+1},{2})=3}",
            &["subproof:", "Check the candidates", "DomainViolation"],
        ),
        (
            "{root2({x+5})-root2({x})=1}",
            &["x + 5 = x + 2*sqrt(x) + 1", "4 = 2*sqrt(x)"],
        ),
        (
            "{4^x-6*2^x+8=0}",
            &["Eq(t^2+Neg(6*t)+8,0)", "Eq(2^x,2)", "Eq(2^x,4)"],
        ),
        (
            "{abs({x-1})+abs({x+2})=5}",
            &[
                "Lt(x,Neg(2))",
                "Eq(Neg(2*x)+Neg(1),5)",
                "Eq(3,5)",
                "Eq(2*x+1,5)",
            ],
        ),
        ("{root2({x+2})>x}", &["Eq(x^2,x+2)", "Ge(x,0)", "x+Neg(2)"]),
    ] {
        let text = walkthrough(&render(input, Locale::En));
        assert!(
            !text.contains("transcendental inequality")
                && links.iter().all(|link| text.contains(link)),
            "{text}"
        );
    }
}

#[test]
fn spanish_captions_follow_the_verified_phase() {
    let exponential = render("{2^(x+1)=16}", Locale::Es);
    assert!(exponential.steps[1].text.contains("exponentes"));
    let check = &exponential.steps.last().unwrap().text;
    assert!(check.contains("ecuación original"));
    let log = render("{log({x-1},{2})+log({x+1},{2})=3}", Locale::Es);
    assert_eq!(check, &log.steps.last().unwrap().text);
    assert!(
        render("{root2({x+2})>x}", Locale::Es)
            .method_label
            .contains("tabla de signos")
    );
}

const CASES: &[(&str, &str)] = &[
    ("rational_simplify", "{frac({x^2-1},{x-1})}"),
    ("rational_pole_equation", "{frac({x^2-1},{x-1})=0}"),
    (
        "rational_two_fractions",
        "{frac({1},{x-1})+frac({1},{x+1})=frac({4},{x^2-1})}",
    ),
    ("radical_extraneous", "{root2({x+1})=x-1}"),
    ("radical_difference", "{root2({2*x-1})-root2({x-4})=2}"),
    ("cubic_factoring", "{x^3-6*x^2+11*x-6=0}"),
    ("absolute_value", "{abs({2*x-4})=10}"),
    ("exponential_quadratic", "{4^x-3*2^x+2=0}"),
    ("logarithmic_extraneous", "{ln({x})+ln({x-1})=ln({6})}"),
];

#[test]
fn m2_equation_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            let rendered = walkthrough(&render(body, locale));
            assert_clean(&rendered);
            let name = format!("{slug}_{}", if locale == Locale::En { "en" } else { "ru" });
            insta::assert_snapshot!(name, rendered);
        }
    }
}
