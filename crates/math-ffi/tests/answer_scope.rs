//! Evidence about candidates must survive rendering, previews and the app bridge.
use math_ffi::{CompletenessDto, LocaleDto, SolveRequest, ffi_solve, ffi_solve_json};

#[test]
fn completeness_is_independent_of_confidence_and_visible_in_every_locale()
-> Result<(), Box<dyn std::error::Error>> {
    for (locale, warning) in [
        (LocaleDto::En, "Others may exist"),
        (LocaleDto::Ru, "Возможны и другие"),
        (LocaleDto::Es, "Podría haber otras"),
        (LocaleDto::Fr, "D’autres sont possibles"),
        (LocaleDto::De, "Weitere sind möglich"),
        (LocaleDto::Ar, "قد توجد حلول أخرى"),
        (LocaleDto::Zh, "可能还有其他解"),
        (LocaleDto::Pt, "Pode haver outras"),
    ] {
        let request = SolveRequest {
            protocol_input: "{tan({x+frac({root2({3})},{2})})=1}".to_owned(),
            locale,
            ..Default::default()
        };
        let response = ffi_solve(&request);
        assert!(response.ok && response.verified, "{:?}", response.error);
        assert_eq!(response.completeness, Some(CompletenessDto::SoundOnly));
        assert_eq!(response.confidence, "numeric");
        assert!(
            response.confidence_label.contains(warning),
            "{locale:?} {}",
            response.confidence_label
        );
        assert_eq!(response.verify.confidence_label, response.confidence_label);
        let preview = SolveRequest {
            preview_only: true,
            ..request
        };
        let json = ffi_solve_json(&serde_json::to_string(&preview)?);
        let wire: serde_json::Value = serde_json::from_str(&json)?;
        assert_eq!(wire["completeness"], "sound_only");
        assert_eq!(wire["confidence_label"], response.confidence_label);
        assert_eq!(wire["answer"], response.answer);
        assert_eq!(wire["steps"], serde_json::json!([]));
    }
    Ok(())
}

#[test]
fn verified_full_answer_and_failure_have_different_scopes() {
    let full = ffi_solve(&SolveRequest {
        protocol_input: "{x^2-1=0}".to_owned(),
        ..Default::default()
    });
    assert!(full.ok && full.verified);
    assert_eq!(full.completeness, Some(CompletenessDto::Complete));
    assert!(!full.confidence_label.contains("Others may exist"));
    let error = ffi_solve(&SolveRequest::default());
    assert!(!error.ok);
    assert!(error.completeness.is_none());
}

#[test]
fn an_exact_witness_does_not_imply_a_complete_set() {
    let response = ffi_solve(&SolveRequest {
        protocol_input: "{abs({x}) (2-x)=5x}".to_owned(),
        locale: LocaleDto::Ru,
        ..Default::default()
    });
    assert!(response.ok && response.verified, "{:?}", response.error);
    assert_eq!(response.confidence, "proved");
    assert_eq!(response.completeness, Some(CompletenessDto::SoundOnly));
    assert!(response.confidence_label.contains("Возможны и другие"));
    assert!(!response.confidence_label.contains("численно"));
}
