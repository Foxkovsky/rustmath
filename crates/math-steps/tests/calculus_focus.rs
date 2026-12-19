mod common;

use common::{render, render_with, walkthrough};
use math_core::{AnalysisMode, Opts};
use math_steps::Locale;

#[test]
fn extrema_appear_with_their_coordinates_in_the_walkthrough() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    for input in ["{x^2-4*x+3}", "{abs({x-2})-1}"] {
        let result = render_with(input, &opts, Locale::Ru);
        let text = walkthrough(&result);
        assert!(result.verified && text.contains("f(2) = "), "{text}");
        assert!(text.contains("локальный минимум в (2, Neg(1))"), "{text}");
    }
}

#[test]
fn rational_asymptotes_show_division_and_signed_limits() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties);
    let result = render_with("{frac({x+1},{x-2})}", &opts, Locale::Ar);
    let text = walkthrough(&result);
    assert!(result.verified && text.contains("3/x+Neg(2)"), "{text}");
    assert!(
        text.contains("lim_{x->2-}") && text.contains("lim_{x->2+}"),
        "{text}"
    );
    assert!(text.contains("Eq(f'(x),"), "{text}");
}

#[test]
fn higher_derivatives_identify_the_order_and_expose_the_last_product_expansion() {
    let result = render(
        "{nderivation_diff({x},{2},{\\e^(2x) cos({x})})}",
        Locale::Fr,
    );
    let text = walkthrough(&result);
    assert!(
        result.verified && text.contains("f'(x)") && text.contains("f''(x)"),
        "{text}"
    );
    assert!(
        matches!(&result.steps[1].detail,
            Some(math_steps::StepDetailCard::SubProof { proof })
                if proof.steps.iter().all(|s| s.verified)
                    && proof.steps.iter().any(|s| s.after.matches("cos(").count() >= 2
                        && s.after.matches("sin(").count() >= 2)
        ),
        "{text}"
    );
}

#[test]
fn calculus_transitions_explain_the_verified_result() {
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
        let log = render("{integral({frac({1},{2x+1})},{x})}", locale);
        let text = walkthrough(&log);
        assert!(
            log.verified
                && text.contains("Eq(u,2*x+1)")
                && text.contains("Eq(du,2*dx)")
                && text.contains("integral(1/u) du/2"),
            "{text}"
        );
        let fractions = render("{integral({frac({1},{x^2-1})},{x})}", locale);
        assert_ne!(fractions.steps[0].text, fractions.steps[1].text);
        assert_eq!(fractions.domain_spans.len(), 3);
        let improper = render("{integral_def({1},{inf},{frac({1},{x^2})},{x})}", locale);
        let text = walkthrough(&improper);
        assert!(improper.verified && text.contains("1/t"), "{text}");
        let ode = render("{derivation_prime({y})+y=\\e^x}", locale);
        let text = walkthrough(&ode);
        assert!(
            ode.verified && text.contains("Eq(d/dx(y*e^x),e^2*x)"),
            "{text}"
        );
        assert_eq!(
            ode.steps[1].why_id.as_deref(),
            Some("ode_linear_integrating_factor")
        );
        assert!(ode.steps[1].why.as_ref().is_some_and(|why| {
            why.explanation_spans(locale)
                .iter()
                .any(|s| matches!(s, math_steps::TextSpan::Math { .. }))
        }));
    }
}
