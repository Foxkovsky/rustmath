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
