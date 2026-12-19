//! The inverse, period, and example must all refer to the function being solved.
mod common;

use common::{render, spans};
use math_steps::{Locale, TheoryCatalog};

const LOCALES: [Locale; 8] = [
    Locale::Ru,
    Locale::En,
    Locale::Ar,
    Locale::Zh,
    Locale::Fr,
    Locale::Es,
    Locale::De,
    Locale::Pt,
];

#[test]
fn principal_and_periodic_steps_use_the_same_trigonometric_function() {
    for (problem, name, inverse) in [
        ("{cos({2x})=frac({-root2({2})},{2})}", "cos", "acos"),
        ("{tan({x})=1}", "tan", "atan"),
        ("{cot({x})=root2({3})}", "cot", "acot"),
        ("{tan({x})^-1=2}", "cot", "acot"),
    ] {
        for locale in LOCALES {
            let solved = render(problem, locale);
            assert!(solved.verified);
            for step in [&solved.steps[0], &solved.steps[solved.steps.len() - 1]] {
                let rule = &solved.theory_cards[step.why_id.as_deref().unwrap_or_default()];
                let formula = spans(&rule.formula_spans(locale));
                assert!(
                    formula.contains(&format!("{inverse}(a)")),
                    "{problem}: {formula}"
                );
                assert!(formula.contains("ℤ"), "{formula}");
                assert!(
                    rule.example_before.contains(&format!("{name}(")),
                    "{problem}"
                );
                let example = spans(&rule.example_after_spans(locale));
                assert!(
                    example.contains("pi*k") && example.contains("ℤ"),
                    "{example}"
                );
                assert_eq!(example.contains("2*pi*k"), name == "cos", "{example}");
            }
        }
    }
}

#[test]
fn sine_inequality_shows_both_boundaries_and_translates_them_together() -> Result<(), &'static str>
{
    let catalog = TheoryCatalog::builtin();
    for locale in LOCALES {
        let angles = catalog
            .get("trig_ineq_boundary_angles")
            .ok_or("missing angles")?;
        let formula = spans(&angles.formula_spans(locale));
        assert!(
            formula.contains("asin(a)") && formula.contains("Le(|a|,1)"),
            "{formula}"
        );
        let example = spans(&angles.example_after_spans(locale));
        assert!(
            example.contains("pi/6") && example.contains("5*pi/6"),
            "{example}"
        );
        let intervals = catalog.get("trig_ineq_basic").ok_or("missing interval")?;
        let formula = spans(&intervals.formula_spans(locale));
        assert!(
            formula.contains("Le(|a|,1)") && formula.contains("ℤ"),
            "{formula}"
        );
        assert_eq!(formula.matches("2*pi*k").count(), 2, "{formula}");
    }
    Ok(())
}
