//! Operation-specific explanations for closed arithmetic and table values.
mod common;

use common::{render, spans, walkthrough};
use math_steps::{Locale, TheoryCatalog};

#[test]
fn completed_square_card_keeps_the_guard_and_both_roots() -> Result<(), &'static str> {
    let card = TheoryCatalog::builtin()
        .get("quad_complete_square_solve")
        .ok_or("missing square rule")?;
    for locale in [Locale::Ru, Locale::En, Locale::Ar, Locale::Zh] {
        let rule = spans(&card.formula_spans(locale));
        assert!(
            rule.contains("Ge(q,0)") && rule.contains("+-sqrt(q)"),
            "{rule}"
        );
        let example = spans(&card.example_after_spans(locale));
        assert_eq!(example, "Neg(5), Neg(1)");
    }
    Ok(())
}

#[test]
fn radical_and_factor_rules_state_their_hypotheses() -> Result<(), &'static str> {
    let catalog = TheoryCatalog::builtin();
    for locale in [Locale::Ru, Locale::En, Locale::De] {
        let radical = catalog.get("radical_denest").ok_or("missing radical")?;
        let rule = spans(&radical.formula_spans(locale));
        assert!(
            rule.contains("Ge(x,0)") && rule.contains("Ge(y,0)"),
            "{rule}"
        );
        assert!(
            rule.contains("sqrt(x*y)") && rule.contains("sqrt(x)+sqrt(y)"),
            "{rule}"
        );
        let factor = catalog
            .get("poly_factor_rational_roots")
            .ok_or("missing factor")?;
        let rule = spans(&factor.formula_spans(locale));
        assert!(
            rule.contains("Eq(P(r),0)") && rule.contains("Q(x)"),
            "{rule}"
        );
    }
    Ok(())
}

#[test]
fn division_example_does_not_repeat_the_simplified_result() -> Result<(), &'static str> {
    for (id, expected) in [
        ("kernel_divide_leading_coeff", "Eq(x,12/4) = 3"),
        ("divide_leading_coeff", "Eq(x,12/3) = 4"),
    ] {
        let card = TheoryCatalog::builtin().get(id).ok_or("missing division")?;
        assert_eq!(spans(&card.example_after_spans(Locale::Ru)), expected);
    }
    Ok(())
}

#[test]
fn repeated_denominator_exclusions_appear_once_in_the_summary() {
    let card = render("{1/(x-2)+1/(x+2)=4/(x^2-4)}", Locale::Es);
    let summary = spans(&card.steps[0].summary_spans);
    assert_eq!(summary.matches("Neq(x,").count(), 2, "{summary}");
    assert!(summary.contains("Neq(x,2)") && summary.contains("Neq(x,Neg(2))"));
    let text = walkthrough(&card);
    assert!(
        text.contains("x^2+Neg(4)") && text.contains("Neq(x,Neg(2))"),
        "{text}"
    );
}

#[test]
fn literal_square_uses_square_theory_and_keeps_both_real_signs() {
    let opts = math_core::Opts::new().with_target_var(math_core::SymbolId::new("r"));
    let result = common::render_with("{A=pi*r^2}", &opts, Locale::De);
    let text = walkthrough(&result);
    assert!(
        result.verified && text.contains("-sqrt(A/pi), sqrt(A/pi)"),
        "{text}"
    );
    assert_eq!(
        result.steps.last().and_then(|step| step.why_id.as_deref()),
        Some("quad_complete_square_solve")
    );
    assert!(!result.theory_cards.contains_key("literal_clear_denom"));
}

#[test]
fn each_reduction_explains_the_operation_that_changed() {
    let input = "{(frac({2},{3}))^(-2)+root({3},{-27})-abs({-5})}";
    for locale in [Locale::Ru, Locale::En, Locale::Fr, Locale::Pt] {
        let solution = render(input, locale);
        let text = walkthrough(&solution);
        assert!(solution.verified, "{text}");
        let why: Vec<_> = solution.steps.iter().map(|s| s.why_id.as_deref()).collect();
        assert_eq!(
            why,
            [
                Some("arith_negative_power"),
                Some("root_nth_exact"),
                Some("abs_nonnegative_arg"),
                Some("kernel_combine_fractions")
            ],
            "{text}"
        );
        assert!(solution.steps.windows(2).all(|s| s[0].text != s[1].text));
        assert!(
            text.contains("3/2)^2") && text.contains("9+Neg(12)+Neg(20)"),
            "{text}"
        );
    }
}

#[test]
fn adding_principal_angles_uses_the_denominator_after_table_lookup() {
    let result = render("{asin({frac({root2({3})},{2})})+atan({1})}", Locale::Fr);
    let text = walkthrough(&result);
    assert!(result.verified && text.contains("4*pi+3*pi"), "{text}");
    assert_eq!(
        result.steps[1].why_id.as_deref(),
        Some("kernel_combine_fractions")
    );
    assert_ne!(result.steps[1].text, result.steps[0].text);
}

#[test]
fn compound_fraction_shows_each_denominator_and_reciprocal() {
    let result = render("{(3/4-1/6)/(5/12+1/3)}", Locale::Ru);
    let text = walkthrough(&result);
    assert!(
        result.verified && text.contains("9+Neg(2)") && text.contains("5+4"),
        "{text}"
    );
    assert_eq!(
        result.steps[0].why_id.as_deref(),
        Some("kernel_combine_fractions")
    );
    assert_eq!(
        result.steps[1].why_id.as_deref(),
        Some("kernel_combine_fractions")
    );
    assert_eq!(result.steps[2].why_id.as_deref(), Some("div_fractions"));
    let rule = spans(&result.theory_cards["div_fractions"].formula_spans(Locale::Ru));
    assert!(
        rule.contains("Neq(b*c*d,0)") && rule.contains("a/b*d/c"),
        "{rule}"
    );
    assert!(!result.steps[2].text.contains("показател"), "{text}");
    assert!(text.contains("7/12*4/3"), "{text}");
}

#[test]
fn decimal_product_and_quotient_expand_before_subtraction() {
    let result = render("{2.5*4-1.2/0.4}", Locale::Fr);
    let text = walkthrough(&result);
    assert!(result.verified && text.contains("20/2 = 10"), "{text}");
    assert!(
        text.contains("6/5*5/2") && text.contains(" = Neg(3)"),
        "{text}"
    );
}
