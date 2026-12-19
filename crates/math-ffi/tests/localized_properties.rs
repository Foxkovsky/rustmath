//! Property labels and verification must follow the requested wire locale.

use math_ffi::{SolveResponse, ffi_solve_json};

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
