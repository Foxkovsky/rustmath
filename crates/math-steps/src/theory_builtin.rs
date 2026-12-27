//! Runtime assembly of the embedded theory cards.
use super::TheoryCatalog;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn load(base: &[&str], school: &[&str]) -> TheoryCatalog {
    let mut catalog = layer(base);
    catalog.cards.extend(layer(school).cards);
    catalog
}

// Keep the strict parser as the usual path and as the build-time audit.
// Recovery is only for the embedded UI, where an unavailable example
// must not discard the explanations for every other rule.
fn layer(sources: &[&str]) -> TheoryCatalog {
    if let Ok(catalog) = TheoryCatalog::from_json_sources(sources) {
        return catalog;
    }
    let mut recovered = TheoryCatalog::default();
    let mut seen = BTreeSet::new();
    for raw in sources {
        if super::duplicate_top_key(raw).is_some() {
            continue;
        }
        let Ok(entries) = serde_json::from_str::<BTreeMap<String, serde_json::Value>>(raw) else {
            continue;
        };
        for (id, value) in entries {
            if !seen.insert(id.clone()) {
                // Conflicting records in one layer have no clear precedence.
                recovered.cards.remove(&id);
                continue;
            }
            if let Ok(raw_card) = serde_json::from_value::<super::RawCard>(value)
                && let Ok(card) = raw_card.into_card(&id)
            {
                recovered.cards.insert(id, card);
            }
        }
    }
    recovered
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn a_conflicting_record_is_omitted_without_hiding_unrelated_rules() {
        let card = json!({"formula":"1=1","text":{"en":"Identity.","ru":"Identity."},"example":{"before":"{1}","after":"{1}"}});
        let first = json!({"valid":card,"ambiguous":card}).to_string();
        let other = json!({"ambiguous":card}).to_string();
        let sources = [first.as_str(), other.as_str()];
        assert!(TheoryCatalog::from_json_sources(&sources).is_err());
        let shown = load(&sources, &["{"]);
        assert_eq!(shown.len(), 1);
        assert!(shown.get("valid").is_some());
    }

    #[test]
    fn one_invalid_example_cannot_hide_other_rules_or_school_overrides() {
        let card = json!({"formula":"1+1=2","text":{"en":"Add one.","ru":"Add one."},"example":{"before":"{1+1}","after":"{2}"}});
        let mut bad = card.clone();
        bad["example"] = json!({"before":"{("});
        let mut replacement = card.clone();
        replacement["formula"] = json!("2=1+1");
        let base = json!({"other":card,"broken":bad,"shared":card}).to_string();
        let school = json!({"shared":replacement,"bad_schema":{}}).to_string();
        assert!(TheoryCatalog::from_json(&base).is_err());
        assert!(TheoryCatalog::from_json(&school).is_err());
        let shown = load(&[&base], &[&school]);
        assert_eq!(shown.len(), 2);
        assert!(shown.get("other").is_some());
        assert_eq!(
            shown.get("shared").map(|c| c.formula.as_str()),
            Some("2=1+1")
        );
        assert!(shown.get("broken").is_none());
        assert!(shown.get("bad_schema").is_none());
    }
}
