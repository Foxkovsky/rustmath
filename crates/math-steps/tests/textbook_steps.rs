//! Focused checks on the visible intermediate work in bilingual walkthroughs.
#![forbid(unsafe_code)]

mod common;

use common::render;
use math_core::display_ast::DisplayNodeKind;
use math_steps::{Locale, StepDetailCard, TextSpan};

#[test]
fn radical_quotients_show_the_expansion_before_cancellation() {
    for input in [
        "{frac({4-3*root2({2})},{(root({4},{2})-root({4},{8}))^2})}",
        "{frac({(root({3},{9})+root2({3}))^2},{root({3},{3})+2*root({6},{3})+1})}",
    ] {
        for locale in [Locale::En, Locale::Ru] {
            let cards = render(input, locale);
            assert!(cards.verified && cards.steps.len() >= 2);
            let first = &cards.steps[0];
            let next = &cards.steps[1];
            assert!(first.verified && next.verified);
            assert!(matches!(
                first.after_display.as_ref().map(|d| &d.node),
                Some(DisplayNodeKind::Frac { .. })
            ));
            assert_ne!(first.before, first.after);
            assert_eq!(first.after, next.before);
            assert_ne!(next.before, next.after);
            assert_ne!(first.title_spans, next.title_spans);
        }
    }
}

#[test]
fn prime_factor_calculation_names_the_operation_even_for_a_prime() {
    for locale in [Locale::En, Locale::Ru] {
        let cards = render("{prime_factor({97})}", locale);
        let step = &cards.steps[0];
        assert!(matches!(
            &step.detail,
            Some(StepDetailCard::Calculations { lines })
                if lines.first().is_some_and(|line| line.lhs == step.before_display
                    && line.chain.last() == step.after_display.as_ref())
        ));
    }
}

#[test]
fn unchanged_expressions_have_structural_summaries() {
    for input in [
        "{mfrac({2},{1},{3})}",
        "{sin({x})+x*cos({x})}",
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})}",
        r"{1+\i}",
    ] {
        for locale in [Locale::En, Locale::Ru] {
            let cards = render(input, locale);
            assert!(cards.verified);
            assert!(
                cards.steps.last().is_some_and(|step| {
                    step.summary_spans
                        .iter()
                        .any(|s| matches!(s, TextSpan::Math { .. }))
                        && step
                            .summary_spans
                            .iter()
                            .any(|s| matches!(s, TextSpan::Text { .. }))
                }),
                "{input}"
            );
        }
    }
}

#[test]
fn system_with_a_double_eigenvalue_explains_the_jordan_chain() {
    let input = "{system({=({derivation_diff({t},{x})},{-x+2*y})},{=({derivation_diff({t},{y})},{-2*x-5*y})},{=({function({x},{0})},{0})},{=({function({y},{0})},{1})})}";
    for locale in [Locale::En, Locale::Ru] {
        let cards = render(input, locale);
        assert!(cards.verified);
        assert!(cards.steps.iter().any(|s| s.rule_id == "matrix_eigen_eval"
            && s.text.contains(if locale == Locale::En {
                "Jordan"
            } else {
                "жордан"
            })));
    }
}

#[test]
fn monomial_division_shows_each_remainder_after_subtraction() -> Result<(), &'static str> {
    for locale in [Locale::En, Locale::Ru] {
        let cards = render("{frac({x^2+x+1},{x})}", locale);
        assert!(cards.verified);
        let division = cards
            .steps
            .iter()
            .find(|step| step.rule_id == "poly_long_division");
        let Some(StepDetailCard::Calculations { lines }) =
            division.and_then(|step| step.detail.as_ref())
        else {
            return Err("expected a calculation for each division round");
        };
        assert_eq!(lines.len(), 2);
        assert_eq!(lines[0].chain.len(), 2);
        assert_eq!(lines[1].chain.len(), 3);
        for line in lines {
            assert!(line.chain.windows(2).all(|pair| pair[0] != pair[1]));
        }
    }
    Ok(())
}

#[test]
fn symbolic_sum_conclusion_links_the_original_bounds_to_the_closed_form() -> Result<(), &'static str>
{
    for locale in [Locale::En, Locale::Ru] {
        let cards = render("{sigma_def({i},{1},{n},{i})}", locale);
        assert!(cards.verified);
        let [first, last] = cards.steps.as_slice() else {
            return Err("expected a formula and a conclusion");
        };
        assert_ne!(first.title_spans, last.title_spans);
        let [TextSpan::Math { display }] = last.summary_spans.as_slice() else {
            return Err("expected a closed-form identity");
        };
        let DisplayNodeKind::Rel { left, right, .. } = &display.node else {
            return Err("expected the sum and its closed form");
        };
        assert!(matches!(left.node, DisplayNodeKind::Sigma { .. }));
        assert_eq!(Some(right.as_ref()), last.after_display.as_ref());
    }
    Ok(())
}
