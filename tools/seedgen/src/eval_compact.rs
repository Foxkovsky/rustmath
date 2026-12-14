//! Compact grouped JSONL decoder for real-world evaluation corpora.
//!
//! Each line defines one group sharing `subtopic_id`, `target_stage`, optional
//! `status` (defaults to `active`), optional `oracle_check` (defaults to `true`),
//! and optional `rubric`, followed by compact case entries: either `[id, input]`
//! or an object carrying per-case overrides.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use serde::Deserialize;

use crate::eval_schema::{
    CaseStatus, MethodStepRubric, RealWorldCase, RealWorldCorpus, StageVersion, StepRubric,
};

fn default_active() -> CaseStatus {
    CaseStatus::Active
}

fn default_true() -> bool {
    true
}

#[derive(Deserialize)]
struct CompactGroup {
    subtopic_id: String,
    target_stage: StageVersion,
    #[serde(default = "default_active")]
    status: CaseStatus,
    #[serde(default = "default_true")]
    oracle_check: bool,
    #[serde(default)]
    rubric: StepRubric,
    cases: Vec<CompactEntry>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum CompactEntry {
    Pair([String; 2]),
    Full(Box<CompactFullEntry>),
}

#[derive(Deserialize)]
struct CompactFullEntry {
    id: String,
    input: String,
    #[serde(default)]
    description: String,
    #[serde(default)]
    target_var: Option<String>,
    #[serde(default)]
    system_vars: Option<Vec<String>>,
    #[serde(default)]
    area_mode: bool,
    #[serde(default)]
    deriv_order: Option<u8>,
    #[serde(default)]
    allow_complex: bool,
    #[serde(default)]
    analysis_mode: Option<String>,
    #[serde(default)]
    method: Option<String>,
    #[serde(default)]
    expected_reject: Option<String>,
    #[serde(default)]
    preview_only: bool,
    #[serde(default)]
    primary_methods: Vec<String>,
    #[serde(default)]
    required_alternatives: Vec<String>,
    #[serde(default)]
    method_rubrics: BTreeMap<String, MethodStepRubric>,
}

/// Decodes a grouped JSONL shard into a flat [`RealWorldCorpus`].
///
/// # Errors
/// Returns an error with the 1-based line number on any malformed JSONL line.
pub fn decode_jsonl(text: &str) -> Result<RealWorldCorpus, String> {
    let mut cases = Vec::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut group: CompactGroup =
            serde_json::from_str(line).map_err(|e| format!("line {}: {e}", idx + 1))?;
        let entries = std::mem::take(&mut group.cases);
        for entry in entries {
            cases.push(expand_entry(&group, entry));
        }
    }
    Ok(RealWorldCorpus { cases })
}

fn expand_entry(group: &CompactGroup, entry: CompactEntry) -> RealWorldCase {
    match entry {
        CompactEntry::Pair([id, input]) => RealWorldCase {
            id,
            subtopic_id: group.subtopic_id.clone(),
            target_stage: group.target_stage,
            status: group.status,
            input,
            description: String::new(),
            target_var: None,
            system_vars: None,
            area_mode: false,
            deriv_order: None,
            allow_complex: false,
            analysis_mode: None,
            method: None,
            expected_reject: None,
            oracle_check: group.oracle_check,
            preview_only: false,
            rubric: group.rubric.clone(),
            primary_methods: Vec::new(),
            required_alternatives: Vec::new(),
            method_rubrics: BTreeMap::new(),
        },
        CompactEntry::Full(full) => RealWorldCase {
            id: full.id,
            subtopic_id: group.subtopic_id.clone(),
            target_stage: group.target_stage,
            status: group.status,
            input: full.input,
            description: full.description,
            target_var: full.target_var,
            system_vars: full.system_vars,
            area_mode: full.area_mode,
            deriv_order: full.deriv_order,
            allow_complex: full.allow_complex,
            analysis_mode: full.analysis_mode,
            method: full.method,
            expected_reject: full.expected_reject,
            oracle_check: group.oracle_check,
            preview_only: full.preview_only,
            rubric: group.rubric.clone(),
            primary_methods: full.primary_methods,
            required_alternatives: full.required_alternatives,
            method_rubrics: full.method_rubrics,
        },
    }
}
