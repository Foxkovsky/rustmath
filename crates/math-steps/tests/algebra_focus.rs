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
fn radical_equality_shows_the_rejected_candidate_and_keeps_domain_separate() {
    for locale in LOCALES {
        let solved = render("{root2({x+2})>x}", locale);
        let text = common::walkthrough(&solved);
        assert!(text.contains("Ge(x,Neg(2))"), "{text}");
        assert!(text.contains("Lt(Neg(1),0)"), "{text}");
        assert_eq!(spans(&solved.steps[1].title_spans), "Eq(sqrt(x+2),x)");
        assert!(text.contains("Eq(f(x),Neg(x)+sqrt(x+2))"), "{text}");
        assert_eq!(spans(&solved.steps[1].summary_spans), "Eq(x,2)");
        assert_eq!(
            solved.steps[1].why_id.as_deref(),
            Some("radical_eq_isolate_square")
        );
    }
}

#[test]
fn no_equality_root_does_not_mean_the_inequality_is_empty() {
    let solved = render("{root2({x})>-2}", Locale::Ru);
    assert!(solved.verified);
    assert_eq!(spans(&solved.steps[1].title_spans), "Eq(sqrt(x),Neg(2))");
    assert_eq!(spans(&solved.steps[1].summary_spans), "∅");
    assert!(
        solved
            .steps
            .last()
            .is_some_and(|s| spans(&s.summary_spans).contains("0 (in)"))
    );
}

#[test]
fn two_possible_sums_give_both_quadratics() {
    let result = render("{system({x^2+y^2=13},{x*y=6})}", Locale::Ru);
    let text = common::walkthrough(&result);
    assert!(text.contains("(x+y)^2 = 13+2*6 = 25"), "{text}");
    assert!(text.contains("Eq(|x+y|,5)"), "{text}");
    assert!(
        result.steps[0].text.contains("Виета") && !result.steps[0].text.contains("к квадратному")
    );
    assert_eq!(
        spans(&result.steps[1].summary_spans),
        "Eq(x,Neg(3)) ∨ Eq(x,Neg(2)) ∨ Eq(x,2) ∨ Eq(x,3)"
    );
}

#[test]
fn circle_line_shows_substitution_roots_and_coordinate_calculations() {
    for locale in LOCALES {
        let result = render("{system({=({x^2+y^2},{25})},{=({x-y},{1})})}", locale);
        let text = common::walkthrough(&result);
        assert!(result.verified && text.contains("calc: x = y+1"), "{text}");
        assert!(text.contains("Eq(y^2+(y+1)^2,25)"), "{text}");
        assert_eq!(
            spans(&result.steps[1].summary_spans),
            "Eq(y,Neg(4)) ∨ Eq(y,3)"
        );
        assert!(text.contains("x_1 = 1+Neg(4) = Neg(3)"), "{text}");
        assert!(text.contains("x_2 = 1+3 = 4"), "{text}");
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
