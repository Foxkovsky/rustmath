//! Operation-specific explanations for closed arithmetic and table values.
mod common;

use common::{render, walkthrough};
use math_steps::Locale;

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
