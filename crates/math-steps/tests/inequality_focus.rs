//! Distinguish the zero of the absolute-value argument from the solution endpoints.
mod common;

use common::{render, walkthrough};
use math_steps::Locale;

#[test]
fn absolute_value_shows_the_double_bound_and_the_inner_zero() {
    for (input, relation, residual) in [
        (
            "{abs({2x+1})<=5}",
            "Le(Le(Neg(5),2*x+1),5)",
            "Eq(f(x),|2*x+1|+Neg(5))",
        ),
        (
            "{5>abs({2x+1})}",
            "Lt(Lt(Neg(5),2*x+1),5)",
            "Eq(f(x),Neg(|2*x+1|)+5)",
        ),
    ] {
        let result = render(input, Locale::Fr);
        let text = walkthrough(&result);
        assert!(result.verified && text.contains(relation), "{text}");
        assert!(text.contains("Eq(2*x+1,0)"), "{text}");
        assert!(text.contains("Eq(x,Neg(1/2))"), "{text}");
        assert!(text.contains(residual), "{text}");
        assert_eq!(result.steps[0].why_id.as_deref(), Some("ineq_abs_split"));
    }
}

#[test]
fn outside_a_positive_radius_uses_two_rays() {
    let result = render("{abs({1-2x})>=3}", Locale::De);
    let text = walkthrough(&result);
    assert!(
        text.contains(" ∨ ") && text.contains("Le(") && text.contains("Ge("),
        "{text}"
    );
}

#[test]
fn guarded_power_steps_have_localized_reasons_and_display_math() -> Result<(), &'static str> {
    let locales = [
        Locale::En,
        Locale::Ru,
        Locale::Es,
        Locale::Fr,
        Locale::De,
        Locale::Ar,
        Locale::Zh,
        Locale::Pt,
    ];
    for (problem, key) in [
        ("{2^(x*x^0)<=4^x}", "ineq_nonzero_power"),
        ("{2^(x*x^0)<=4^x}", "ineq_common_base"),
        (
            "{frac({x^2+2},{root2({x^2+x^0})})>=2}",
            "ineq_square_positive",
        ),
    ] {
        let mut titles = std::collections::BTreeSet::new();
        let mut reasons = std::collections::BTreeSet::new();
        for locale in locales {
            let result = render(problem, locale);
            let text = common::walkthrough_with_display(&result);
            common::assert_clean(&text);
            let step = result
                .steps
                .iter()
                .find(|step| step.why_id.as_deref() == Some(key))
                .ok_or("missing verified step")?;
            assert!(
                step.verified && step.before_display.is_some() && step.after_display.is_some(),
                "{text}"
            );
            assert!(titles.insert(step.text.clone()), "{key} {locale:?}");
            let why = result.theory_cards.get(key).ok_or("missing theory card")?;
            assert!(
                reasons.insert(why.explanation(locale).to_string()),
                "{key} {locale:?}"
            );
            assert!(
                why.formula_spans(locale)
                    .iter()
                    .any(|span| matches!(span, math_steps::TextSpan::Math { .. }))
            );
            let points = result
                .steps
                .iter()
                .find(|step| step.rule_id == "ineq_find_critical_points")
                .ok_or("missing boundaries")?;
            assert_eq!(points.why_id.as_deref(), Some("ineq_find_critical_points"));
            assert!(
                points
                    .title_spans
                    .iter()
                    .any(|span| matches!(span, math_steps::TextSpan::Text { .. })),
                "{text}"
            );
        }
    }
    Ok(())
}
