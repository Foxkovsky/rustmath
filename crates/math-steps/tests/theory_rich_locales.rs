use math_steps::{Locale, TextSpan, TheoryCatalog};

#[test]
fn reduced_systems_show_both_quadratic_branches() -> Result<(), &'static str> {
    let catalog = TheoryCatalog::builtin();
    let reduced = catalog
        .get("system_nonlinear_solve_reduced")
        .ok_or("missing reduction")?;
    let quadratic = catalog
        .get("kernel_apply_quadratic_formula")
        .ok_or("missing quadratic formula")?;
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
        assert!(
            reduced
                .formula_spans(locale)
                .ends_with(&quadratic.formula_spans(locale)),
            "{locale:?}"
        );
    }
    Ok(())
}

#[test]
fn localized_formula_preserves_math_and_translates_connectives() -> Result<(), &'static str> {
    let card = TheoryCatalog::builtin()
        .get("abs_eq_split_cases")
        .ok_or("missing absolute value card")?;
    let es = card.formula_spans(Locale::Es);
    assert!(es.contains(&TextSpan::text(" o ")));
    assert!(!es.contains(&TextSpan::text(" or ")));
    assert!(
        card.example_after_spans(Locale::De)
            .contains(&TextSpan::text(" oder "))
    );
    assert_eq!(math(&es), math(&card.formula_spans_en));
    Ok(())
}

fn math(spans: &[TextSpan]) -> Vec<&TextSpan> {
    spans
        .iter()
        .filter(|span| matches!(span, TextSpan::Math { .. }))
        .collect()
}

#[test]
fn rich_explanations_keep_every_math_node_in_order() {
    let mut rich_cards = 0;
    for (id, card) in TheoryCatalog::builtin().iter() {
        let expected = math(&card.text_spans_en);
        if expected.is_empty() {
            continue;
        }
        rich_cards += 1;
        for locale in [
            Locale::Es,
            Locale::Fr,
            Locale::De,
            Locale::Ar,
            Locale::Zh,
            Locale::Pt,
        ] {
            let spans = card.explanation_spans(locale);
            assert_eq!(math(&spans), expected, "{id} {locale:?}");
            assert_ne!(spans, card.text_spans_en, "{id} {locale:?}");
            assert!(
                spans
                    .iter()
                    .any(|span| matches!(span, TextSpan::Text { text } if !text.trim().is_empty())),
                "{id} {locale:?}"
            );
        }
    }
    assert_eq!(rich_cards, 13);
}
