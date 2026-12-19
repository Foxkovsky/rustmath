use math_ffi::{LocaleDto, SolveRequest, ffi_solve};

#[test]
fn localized_requests_render_explanations_and_theory() -> serde_json::Result<()> {
    let solve = |locale| {
        ffi_solve(&SolveRequest {
            protocol_input: "{2x+3=7}".into(),
            locale,
            ..Default::default()
        })
    };
    let en = solve(LocaleDto::En);
    for tag in ["en", "ru", "es", "fr", "de", "ar", "zh-Hans", "pt-BR"] {
        let locale = serde_json::from_value(serde_json::json!(tag))?;
        let steps_locale = serde_json::from_value(serde_json::json!(tag))?;
        assert_eq!(serde_json::to_value(locale)?, tag);
        let result = solve(locale);
        assert!(result.ok, "{tag}");
        assert!(!result.theory_cards.is_empty());
        if locale != LocaleDto::En {
            assert_ne!(result.steps[0].text, en.steps[0].text, "{tag}");
            for (id, card) in result.theory_cards {
                let source = math_steps::TheoryCatalog::builtin().get(&id);
                assert_eq!(
                    Some(card.explanation.as_str()),
                    source.map(|rule| rule.explanation(steps_locale)),
                    "{tag} {id}"
                );
                assert_ne!(
                    card.explanation, en.theory_cards[&id].explanation,
                    "{tag} {id}"
                );
                assert_ne!(
                    card.explanation_spans,
                    en.theory_cards[&id].explanation_spans
                );
            }
        }
    }
    Ok(())
}
