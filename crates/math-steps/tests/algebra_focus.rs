//! Shared algebra rules should explain the operation visible in this step.
mod common;

use common::{render, spans};
use math_steps::Locale;

const LOCALES: [Locale; 8] = [
    Locale::Ru,
    Locale::En,
    Locale::Ar,
    Locale::Fr,
    Locale::Zh,
    Locale::De,
    Locale::Pt,
    Locale::Es,
];

#[test]
fn radical_steps_distinguish_a_binomial_a_number_and_a_linear_equation() {
    for locale in LOCALES {
        let solved = render("{root2({x+5})-root2({x})=1}", locale);
        let steps = &solved.steps[2].substeps;
        assert!(solved.verified && steps.iter().all(|step| step.verified));
        assert_eq!(steps[1].why_id.as_deref(), Some("kernel_binomial_expand"));
        assert_eq!(steps[4].why_id.as_deref(), Some("pow"));
        assert_ne!(steps[1].text, steps[4].text);
        assert_eq!(
            steps[5].why_id.as_deref(),
            Some("kernel_normalize_standard_form")
        );
        let formula =
            spans(&solved.theory_cards["kernel_normalize_standard_form"].formula_spans(locale));
        assert!(
            formula.contains("Eq(A,B)") && !formula.contains("x^2"),
            "{formula}"
        );
    }
}

#[test]
fn checking_a_sum_of_absolute_values_explains_both_breakpoints() {
    for locale in LOCALES {
        let sum = render("{abs({x-1})+abs({x+2})=5}", locale);
        let single = render("{abs({4*x+3})=17}", locale);
        assert_eq!(
            sum.steps.last().and_then(|s| s.why_id.as_deref()),
            Some("abs_sum_critical_points")
        );
        assert_eq!(
            single.steps.last().and_then(|s| s.why_id.as_deref()),
            Some("abs_eq_split_cases")
        );
    }
}
