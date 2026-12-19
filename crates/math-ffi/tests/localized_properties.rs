//! Property labels and verification must follow the requested wire locale.

use math_ffi::{SolveResponse, ffi_solve_json};

#[test]
fn recovery_identifies_the_input_context() -> serde_json::Result<()> {
    for (protocol, mode, advice) in [
        ("{mod({7},{0})}", None, "segundo argumento"),
        ("{2x+3=7}", Some("function"), "ecuación"),
        ("{sigma_def({k},{0},{5},{frac({1},{k})})}", None, "suma"),
    ] {
        let input = serde_json::json!({
            "protocol_input": protocol, "locale": "es", "analysis_mode": mode
        });
        let result: SolveResponse = serde_json::from_str(&ffi_solve_json(&input.to_string()))?;
        assert!(
            result.error.is_some_and(|e| e.message.contains(advice)),
            "{protocol}"
        );
    }
    Ok(())
}

#[test]
fn localized_conic_properties_keep_symbolic_verification() -> serde_json::Result<()> {
    for (tag, center, proof) in [
        ("es", "Centro", "Demostrado simbólicamente"),
        ("fr", "Centre", "Démontré symboliquement"),
        ("de", "Mittelpunkt", "Symbolisch bewiesen"),
        ("ar", "المركز", "مثبت رمزيًا"),
        ("zh-Hans", "中心", "已通过符号证明"),
        ("pt-BR", "Centro", "Demonstrado simbolicamente"),
    ] {
        let input = serde_json::json!({
            "protocol_input": "{x^2+y^2-1=0}", "locale": tag, "analysis_mode": "conic"
        });
        let raw = ffi_solve_json(&input.to_string());
        let result: SolveResponse = serde_json::from_str(&raw)?;
        assert_eq!(result.verify.overall_confidence, "proved", "{tag}");
        assert_eq!(result.verify.confidence_label, proof, "{tag}");
        assert!(
            result
                .structured_sections
                .iter()
                .flat_map(|s| &s.rows)
                .any(|row| row.label == center),
            "{tag}"
        );
    }
    Ok(())
}
