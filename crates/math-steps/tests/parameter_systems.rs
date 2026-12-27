//! A family must show exactly where its free coordinates can vary.
mod common;

use common::{render, spans};
use math_steps::Locale;

const LINE: &str = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=b})}";
const SINGLE: &str = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=a})}";
const LOCALES: [Locale; 8] = [
    Locale::En,
    Locale::Ru,
    Locale::Fr,
    Locale::De,
    Locale::Es,
    Locale::Ar,
    Locale::Pt,
    Locale::Zh,
];

#[test]
fn the_footer_and_the_family_both_show_the_two_exclusions() {
    for input in [LINE, SINGLE] {
        for locale in LOCALES {
            let result = render(input, locale);
            let footer = spans(&result.answer_spans);
            for (plain, math) in [("y != 0", "Neq(y,0)"), ("y != 1", "Neq(y,1)")] {
                assert!(result.answer.contains(plain), "{}", result.answer);
                assert!(footer.contains(math), "{footer}");
                assert!(
                    result
                        .branches
                        .iter()
                        .any(|b| spans(&b.domain_spans).contains(math)),
                    "{math}"
                );
            }
            if input == SINGLE {
                assert_eq!(result.branches.len(), 1);
                assert!(footer.starts_with("Eq(x,"), "{footer}");
            }
        }
    }
}

#[test]
fn zero_rows_leave_two_free_nonzero_coordinates() {
    let result = render("{system({frac({a},{x})=b},{frac({a},{y})=b})}", Locale::Ru);
    let footer = spans(&result.answer_spans);
    assert!(
        footer.contains("Neq(x,0)") && footer.contains("Neq(y,0)"),
        "{footer}"
    );
}

#[test]
fn determinant_work_survives_localization_and_math_layout() -> Result<(), &'static str> {
    for (input, key) in [
        ("{system({a*x+b*y=2},{x+y=3})}", "system_parameter_minors"),
        (LINE, "system_reciprocal_minors"),
    ] {
        let mut titles = std::collections::BTreeSet::new();
        let mut reasons = std::collections::BTreeSet::new();
        for locale in LOCALES {
            let result = render(input, locale);
            let text = common::walkthrough_with_display(&result);
            common::assert_clean(&text);
            let split = result.steps.get(1).ok_or("missing split")?;
            for node in [&split.before_display, &split.after_display] {
                assert!(
                    matches!(
                        node.as_ref().map(|n| &n.node),
                        Some(math_core::display_ast::DisplayNodeKind::Matrix {
                            augmented_col: Some(2),
                            ..
                        })
                    ),
                    "{text}"
                );
            }
            let prep = result.steps.first().ok_or("missing matrix")?;
            assert!(prep.verified);
            assert_eq!(prep.why_id.as_deref(), Some(key));
            assert_eq!(
                prep.title_spans
                    .iter()
                    .filter(|s| matches!(s, math_steps::TextSpan::Math { .. }))
                    .count(),
                2,
                "{text}"
            );
            assert!(titles.insert(prep.text.clone()), "{locale:?}: {text}");
            let card = result.theory_cards.get(key).ok_or("missing minors")?;
            assert!(
                reasons.insert(card.explanation(locale).to_string()),
                "{locale:?}"
            );
            let Some(math_steps::StepDetailCard::Calculations { lines }) = &prep.detail else {
                return Err("determinants");
            };
            assert_eq!(lines.len(), 3);
            assert!(
                lines
                    .iter()
                    .all(|l| l.formula.is_some() && l.lhs.is_some() && !l.chain.is_empty())
            );
            assert!(text.contains('Δ') && !text.contains("Delta"), "{text}");
        }
    }
    Ok(())
}

#[test]
fn captions_explain_the_case_instead_of_splitting_again() -> Result<(), &'static str> {
    let cross = "{system({frac({1},{x})+frac({1},{y})=a},{frac({1},{x})-frac({1},{y})=b})}";
    for (input, expected) in [
        (
            "{system({a*x+b*y=2},{x+y=3})}",
            &["system_free_line", "system_inconsistent", "system_cramer"][..],
        ),
        (
            cross,
            &["system_reciprocal_result", "system_reciprocal_zero"],
        ),
        (LINE, &["system_reciprocal_line", "system_inconsistent"]),
        (
            "{system({frac({a},{x})=b},{frac({a},{y})=b})}",
            &[
                "system_free_pair",
                "system_reciprocal_zero",
                "system_reciprocal_result",
                "system_inconsistent",
            ],
        ),
    ] {
        let mut translations = std::collections::BTreeMap::new();
        for locale in LOCALES {
            let result = render(input, locale);
            let mut ids = std::collections::BTreeSet::new();
            for b in &result.branches {
                let step = b.steps.first().ok_or("empty branch")?;
                let key = step.why_id.as_deref().ok_or("missing explanation")?;
                assert_ne!(key, "system_parametric_split", "{input} {locale:?}");
                assert!(
                    step.verified && result.theory_cards.contains_key(key),
                    "{input} {locale:?}: {key}"
                );
                ids.insert(key);
                translations
                    .entry(key.to_string())
                    .or_insert_with(std::collections::BTreeSet::new)
                    .insert(step.text.clone());
            }
            assert_eq!(
                ids,
                expected.iter().copied().collect(),
                "{input} {locale:?}"
            );
        }
        for (key, titles) in translations {
            assert_eq!(titles.len(), LOCALES.len(), "{key} {titles:?}");
        }
    }
    Ok(())
}

#[test]
fn projecting_the_pair_explains_which_parameter_values_work() -> Result<(), &'static str> {
    let opts = math_core::Opts::new().with_target_var(math_core::SymbolId::new("a"));
    for (input, ending) in [
        (
            "{system({x+y=a},{2*x+y=3},{x<0},{y>0})}",
            "system_project_conditions",
        ),
        ("{system({x+y=a},{x-y=a},{y>=0})}", "system_project_all"),
        (
            "{system({x+y=a},{x-y=a},{y>0})}",
            "system_project_impossible",
        ),
    ] {
        let mut titles = std::collections::BTreeSet::new();
        let mut reasons = std::collections::BTreeSet::new();
        for locale in LOCALES {
            let result = common::render_with(input, &opts, locale);
            let text = common::walkthrough_with_display(&result);
            common::assert_clean(&text);
            assert_eq!(result.steps.len(), 2, "{text}");
            for (step, (rule, n)) in result
                .steps
                .iter()
                .zip([("system_project_coordinates", 2), (ending, 1)])
            {
                assert!(step.verified, "{text}");
                assert_eq!(step.why_id.as_deref(), Some(rule), "{text}");
                assert_eq!(
                    step.title_spans
                        .iter()
                        .filter(|s| matches!(s, math_steps::TextSpan::Math { .. }))
                        .count(),
                    n,
                    "{text}"
                );
                assert!(titles.insert(step.text.clone()), "{locale:?}: {text}");
                let card = result
                    .theory_cards
                    .get(rule)
                    .ok_or("missing projection theory")?;
                assert!(
                    reasons.insert(card.explanation(locale).to_string()),
                    "{locale:?}"
                );
            }
            if ending == "system_project_conditions" {
                assert!(
                    result.answer.contains('3')
                        && !result.answer.contains('x')
                        && !result.answer.contains('y'),
                    "{text}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn the_ray_intersections_follow_the_parameter_line_in_every_locale() -> Result<(), &'static str> {
    let opts = math_core::Opts::new().with_target_var(math_core::SymbolId::new("x"));
    let mut titles = std::collections::BTreeMap::new();
    let mut explanations = std::collections::BTreeMap::new();
    for (input, roles) in [
        (
            "{system({a*x<1},{x>4*a})}",
            &["lower", "lower", "between", "empty"][..],
        ),
        ("{system({x<=5},{x>=a})}", &["between", "point", "empty"]),
        ("{system({a*x>=0},{a*x<=0})}", &["point", "all", "point"]),
        ("{system({x<=a},{x<=a+1})}", &["upper"]),
    ] {
        for locale in LOCALES {
            let result = common::render_with(input, &opts, locale);
            let text = common::walkthrough_with_display(&result);
            common::assert_clean(&text);
            assert_eq!(result.steps.len(), 1, "{text}");
            assert_eq!(result.branches.len(), roles.len(), "{text}");
            for branch in &result.branches {
                assert_eq!(
                    branch.condition_spans.is_empty(),
                    roles.len() == 1,
                    "{text}"
                );
                assert!(!branch.answer_spans.is_empty(), "{text}");
            }
            for (step, role) in std::iter::once((&result.steps[0], "split")).chain(
                result
                    .branches
                    .iter()
                    .zip(roles)
                    .map(|(b, &r)| (&b.steps[0], r)),
            ) {
                let key = format!("ineq_rays_{role}");
                assert!(step.verified, "{text}");
                assert_eq!(step.why_id.as_deref(), Some(key.as_str()), "{text}");
                titles
                    .entry(role)
                    .or_insert_with(std::collections::BTreeSet::new)
                    .insert(step.text.clone());
                let card = result
                    .theory_cards
                    .get(&key)
                    .ok_or("missing explanation for a ray intersection")?;
                explanations
                    .entry(role)
                    .or_insert_with(std::collections::BTreeSet::new)
                    .insert(card.explanation(locale).to_string());
            }
        }
    }
    for group in [titles, explanations] {
        assert_eq!(group.len(), 7);
        for (role, strings) in group {
            assert_eq!(strings.len(), LOCALES.len(), "{role}");
        }
    }
    Ok(())
}
