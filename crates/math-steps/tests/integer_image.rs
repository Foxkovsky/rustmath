//! Explanations must distinguish a real range from its integer members.
mod common;

use math_steps::{Locale, TextSpan};
use std::collections::BTreeSet;

const LOCALES: [Locale; 8] = [
    Locale::En,
    Locale::Ru,
    Locale::Fr,
    Locale::De,
    Locale::Es,
    Locale::Ar,
    Locale::Pt,
    Locale::Zh,
];

fn query(f: &str, l: &str, h: &str) -> String {
    let segment = format!("{{function({{interval_cc}},{{{l}}},{{{h}}})}}");
    let domain = format!("{{function({{set_in}},{{x}},{segment})}}");
    let image = format!("{{function({{set_builder}},{{{f}}},{domain})}}");
    let set = format!("{{function({{set_inter}},{{function({{set_Z}},{{0}})}},{image})}}");
    format!("{{function({{sum_cond}},{{function({{set_in}},{{y}},{set})}},{{y}})}}")
}

#[test]
fn separate_the_image_integer_range_and_sum() -> Result<(), &'static str> {
    let examples = [
        (
            query("frac({x},{root2({5})})-frac({x^2},{20})+6", "2", "12"),
            "18",
            vec![
                ("nt_quad_image", 2),
                ("nt_integer_endpoints", 3),
                ("nt_range_sum", 0),
            ],
        ),
        (
            query("x^2+1/3", "0", "1/2"),
            "0",
            vec![("nt_quad_image", 2), ("nt_range_empty", 2)],
        ),
    ];
    for (input, expected, rules) in examples {
        let mut titles = BTreeSet::new();
        let mut reasons = BTreeSet::new();
        for locale in LOCALES {
            let result = common::render(&input, locale);
            let text = common::walkthrough_with_display(&result);
            common::assert_clean(&text);
            assert_eq!(result.answer, expected, "{text}");
            assert_eq!(result.steps.len(), rules.len(), "{text}");
            for (step, &(id, n)) in result.steps.iter().zip(&rules) {
                assert!(step.verified, "{text}");
                assert_eq!(step.why_id.as_deref(), Some(id), "{text}");
                assert!(titles.insert(step.text.clone()), "{locale:?} {text}");
                let title = step
                    .title_spans
                    .iter()
                    .filter(|s| matches!(s, TextSpan::Math { .. }))
                    .count();
                assert_eq!(title, n, "{text}");
                let card = result
                    .theory_cards
                    .get(id)
                    .ok_or("missing integer image rule")?;
                assert!(
                    reasons.insert(card.explanation(locale).to_string()),
                    "{locale:?} {id}"
                );
            }
        }
    }
    Ok(())
}
