//! Operation-specific explanations for closed arithmetic and table values.
mod common;

use common::{render, spans, walkthrough};
use math_steps::{Locale, TheoryCatalog};

const LOCALES: [Locale; 8] = [
    Locale::En,
    Locale::Ru,
    Locale::Es,
    Locale::Fr,
    Locale::De,
    Locale::Ar,
    Locale::Zh,
    Locale::Pt,
];

#[test]
fn quadratic_parameter_branches_explain_the_discriminant_including_empty_branches() {
    let opts = math_core::Opts::new().with_target_var(math_core::SymbolId::new("x"));
    for locale in LOCALES {
        let quadratic = common::render_with("{x^2+a*x+1=0}", &opts, locale);
        assert_eq!(quadratic.branches.len(), 3);
        for step in quadratic
            .steps
            .iter()
            .chain(quadratic.branches.iter().flat_map(|b| &b.steps))
        {
            assert_eq!(
                step.why_id.as_deref(),
                Some("param_quad_discriminant"),
                "{locale:?}"
            );
        }
        let linear = common::render_with("{a*x=1}", &opts, locale);
        assert_eq!(
            linear.steps.last().and_then(|s| s.why_id.as_deref()),
            Some("param_eq_case_split")
        );
    }
}

#[test]
fn substitutions_show_both_candidate_values_and_the_range_test() -> Result<(), &'static str> {
    let catalog = TheoryCatalog::builtin();
    for locale in LOCALES {
        let exp = catalog.get("exp_quad_roots").ok_or("missing exponential")?;
        assert_eq!(spans(&exp.example_after_spans(locale)), "1, 3");
        let formula = spans(&exp.formula_spans(locale));
        assert!(
            formula.contains("Gt(t,0)") && formula.contains("Neq(b,1)"),
            "{formula}"
        );
        let trig = catalog.get("trig_eq_quad_roots").ok_or("missing trig")?;
        assert_eq!(spans(&trig.example_after_spans(locale)), "1/2, 1");
        let principal = catalog
            .get("trig_eq_principal_angle")
            .ok_or("missing angle")?;
        let formula = spans(&principal.formula_spans(locale));
        assert!(
            formula.contains("asin(a)") && formula.contains("Le(|a|,1)"),
            "{formula}"
        );
    }
    Ok(())
}

#[test]
fn second_order_example_preserves_two_independent_constants() -> Result<(), &'static str> {
    let card = TheoryCatalog::builtin()
        .get("ode_second_general")
        .ok_or("missing ODE")?;
    for locale in LOCALES {
        let example = spans(&card.example_after_spans(locale));
        assert!(
            example.ends_with("Eq(y,C1*cos(2*x)+C2*sin(2*x))"),
            "{example}"
        );
    }
    Ok(())
}

#[test]
fn symmetric_system_gives_the_polynomial_with_the_two_unknowns_as_roots() -> Result<(), &'static str>
{
    let rule = TheoryCatalog::builtin()
        .get("sys_nonlinear_symmetric")
        .ok_or("missing Vieta")?;
    for locale in LOCALES {
        let symmetric = render("{system({=({x+y},{5})},{=({x y},{6})})}", locale);
        let substitution = render("{system({=({y},{x^2})},{=({y},{x+2})})}", locale);
        assert_ne!(
            symmetric.method_label, substitution.method_label,
            "{locale:?}"
        );
        let formula = spans(&rule.formula_spans(locale));
        assert!(
            formula.contains("t^2") && formula.contains("s*t") && formula.contains("p,0)"),
            "{formula}"
        );
    }
    Ok(())
}

#[test]
fn canonical_form_distinguishes_the_parabola_vertex_from_a_center() -> Result<(), &'static str> {
    for id in ["conic_complete_square", "conic_classify_canonical"] {
        let card = TheoryCatalog::builtin().get(id).ok_or("missing conic")?;
        for (locale, vertex) in [
            (Locale::En, "vertex"),
            (Locale::Ru, "вершин"),
            (Locale::Es, "vértice"),
            (Locale::Fr, "sommet"),
            (Locale::De, "Scheitel"),
            (Locale::Ar, "رأس"),
            (Locale::Zh, "顶点"),
            (Locale::Pt, "vértice"),
        ] {
            let text = spans(&card.explanation_spans(locale));
            assert!(text.contains(vertex), "{id}: {text}");
        }
    }
    Ok(())
}

#[test]
fn sine_formulas_check_the_range_before_taking_the_inverse() -> Result<(), &'static str> {
    let catalog = TheoryCatalog::builtin();
    for locale in LOCALES {
        let basic = catalog.get("trig_eq_basic").ok_or("missing sine")?;
        assert!(spans(&basic.formula_spans(locale)).contains("Le(|a|,1)"));
        let impossible = catalog.get("trig_eq_no_solution").ok_or("missing range")?;
        let formula = spans(&impossible.formula_spans(locale));
        assert!(formula.starts_with("Gt(|a|,1) ⇒ "), "{formula}");
    }
    Ok(())
}

#[test]
fn interval_examples_include_every_breakpoint() -> Result<(), &'static str> {
    let catalog = TheoryCatalog::builtin();
    for locale in LOCALES {
        let points = catalog
            .get("ineq_find_critical_points")
            .ok_or("missing critical points")?;
        assert_eq!(
            spans(&points.example_after_spans(locale)),
            "Eq(x_1,2), Eq(x_2,3)"
        );
        let corners = catalog
            .get("abs_sum_critical_points")
            .ok_or("missing corners")?;
        assert_eq!(
            spans(&corners.example_after_spans(locale)),
            "Eq(x_1,Neg(2)), Eq(x_2,1)"
        );
        let sum = catalog
            .get("series_geometric_params")
            .ok_or("missing geometric sum")?;
        let formula = spans(&sum.formula_spans(locale));
        assert!(formula.contains("Lt(|r|,1)"), "{formula}");
    }
    Ok(())
}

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
