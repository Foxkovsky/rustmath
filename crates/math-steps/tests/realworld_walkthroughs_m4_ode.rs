//! Golden RU/EN didactic walkthroughs for M4 ordinary differential equations.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use common::{assert_clean, render, walkthrough};
use math_steps::{DidacticSolution, Locale};

/// First-order and second-order ODE families with initial-value problems.
const CASES: &[(&str, &str)] = &[
    ("ode_separable", "{derivation_diff({x},{y})=3*y}"),
    (
        "ode_separated_integrals_exp",
        "{integral({frac({1},{y})},{y})=integral({x^2+\\e^(x)},{x})}",
    ),
    (
        "ode_linear_integrating_factor",
        "{derivation_diff({x},{y})+2*y=6}",
    ),
    ("ode_exact", "{2*x*y+x^2*derivation_diff({x},{y})=0}"),
    ("ode_bernoulli", "{derivation_diff({x},{y})+y=x*y^2}"),
    (
        "ode_first_ivp",
        "{system({=({derivation_diff({x},{y})+2*y},{6})},{=({function({y},{0})},{1})})}",
    ),
    (
        "ode_second_distinct_roots",
        "{nderivation_diff({x},{2},{y})-y=0}",
    ),
    (
        "ode_second_repeated_roots",
        "{nderivation_diff({x},{2},{y})+2*derivation_diff({x},{y})+y=0}",
    ),
    (
        "ode_second_complex_roots",
        "{nderivation_diff({x},{2},{y})+y=0}",
    ),
    (
        "ode_second_ivp",
        "{system({=({nderivation_diff({x},{2},{y})+y},{0})},{=({function({y},{0})},{1})},{=({eval_expr({y},{1},{0})},{0})})}",
    ),
    (
        "ode_second_forced_superposition",
        "{nderivation_diff({x},{2},{y})-y=x^2}",
    ),
];

fn snap(slug: &str, locale: Locale, card: &DidacticSolution) {
    assert!(card.verified, "unverified snapshot: {slug}");
    let rendered = walkthrough(card);
    assert_clean(&rendered);
    let code = if locale == Locale::En { "en" } else { "ru" };
    insta::assert_snapshot!(format!("{slug}_{code}"), rendered);
}

#[test]
fn exponential_family_recovers_zero_only_after_ode_division() {
    for locale in [
        Locale::En,
        Locale::Ru,
        Locale::Es,
        Locale::Fr,
        Locale::De,
        Locale::Ar,
        Locale::Zh,
        Locale::Pt,
    ] {
        for rate in [3, -5] {
            let card = render(&format!("{{derivation_prime({{y}})={rate}y}}"), locale);
            let text = walkthrough(&card);
            assert!(
                card.verified && text.contains(&format!("±exp({rate}C1)")),
                "{text}"
            );
            assert!(text.contains("y ≡ 0") && text.contains("K = 0"), "{text}");
        }
        let integrals = walkthrough(&render(CASES[1].1, locale));
        assert!(!integrals.contains("K = 0"), "{integrals}");
    }
}

#[test]
fn m4_ode_walkthroughs_render_full_ru_and_en_snapshots() {
    for (slug, body) in CASES {
        for locale in [Locale::En, Locale::Ru] {
            snap(slug, locale, &render(body, locale));
        }
    }
}
