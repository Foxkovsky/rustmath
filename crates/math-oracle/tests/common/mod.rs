//! Shared corpus loaders (compact TSV + in-memory deterministic `seedgen`).
#![forbid(unsafe_code)]
#![allow(dead_code, clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::AnalysisMode;
use math_oracle::CorpusCase;
use seedgen::eval_corpus::{default_corpus_paths, load_corpus};
use seedgen::eval_schema::CaseStatus;
use seedgen::export::{
    ExportCase, ExportCorpus, export_stratified_corpus, export_stratified_corpus_offset,
};
use serde::Deserialize;

const M1_TSV: &str = include_str!("../corpora/m1.tsv");
const M2_TSV: &str = include_str!("../corpora/m2.tsv");
const M3_TSV: &str = include_str!("../corpora/m3.tsv");
const M4_TSV: &str = include_str!("../corpora/m4.tsv");

#[derive(Default, Deserialize)]
struct TsvExtras {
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
}

pub fn parse_tsv(tsv: &str) -> Vec<CorpusCase> {
    let mut out = Vec::new();
    for (idx, raw) in tsv.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        assert!(
            cols.len() == 3 || cols.len() == 4,
            "invalid TSV row {}: {line}",
            idx + 1
        );
        let extra: TsvExtras = match cols.get(3) {
            Some(raw_json) if !raw_json.is_empty() => {
                serde_json::from_str(raw_json).expect("valid TSV extra JSON")
            }
            _ => TsvExtras::default(),
        };
        out.push(CorpusCase {
            id: cols[0].to_owned(),
            topic: cols[1].to_owned(),
            input: cols[2].to_owned(),
            target_var: extra.target_var,
            system_vars: extra.system_vars,
            area_mode: extra.area_mode,
            deriv_order: extra.deriv_order,
            allow_complex: extra.allow_complex,
            analysis_mode: extra.analysis_mode,
            method: extra.method,
        });
    }
    out
}

fn analysis_mode_str(mode: Option<AnalysisMode>) -> Option<String> {
    mode.map(|m| match m {
        AnalysisMode::ConicSection => "conic_section".to_owned(),
        AnalysisMode::FunctionProperties => "function_properties".to_owned(),
        AnalysisMode::ComplexPolar => "complex_polar".to_owned(),
        other => panic!("unsupported analysis_mode: {other:?}"),
    })
}

pub fn export_to_corpus(corpus: ExportCorpus) -> Vec<CorpusCase> {
    corpus.cases.into_iter().map(export_case).collect()
}

fn export_case(case: ExportCase) -> CorpusCase {
    CorpusCase {
        id: case.id,
        topic: case.topic.to_owned(),
        input: case.input,
        target_var: case.target_var,
        system_vars: case.system_vars,
        area_mode: case.area_mode,
        deriv_order: case.deriv_order,
        allow_complex: case.allow_complex,
        analysis_mode: analysis_mode_str(case.analysis_mode),
        method: case.forced_method.map(str::to_owned),
    }
}

pub fn curated_m1() -> Vec<CorpusCase> {
    parse_tsv(M1_TSV)
}

pub fn curated_m2() -> Vec<CorpusCase> {
    parse_tsv(M2_TSV)
}

pub fn curated_m3() -> Vec<CorpusCase> {
    parse_tsv(M3_TSV)
}

pub fn curated_m4() -> Vec<CorpusCase> {
    parse_tsv(M4_TSV)
}

pub fn seedgen_smoke() -> Vec<CorpusCase> {
    export_to_corpus(export_stratified_corpus(3, None, None, None))
}

pub fn m5_stratified() -> Vec<CorpusCase> {
    export_to_corpus(export_stratified_corpus(45, None, None, None))
}

pub fn v3_scale() -> Vec<CorpusCase> {
    let mut cases = export_to_corpus(export_stratified_corpus_offset(
        45, 10_000, None, None, None,
    ));
    cases.extend(export_to_corpus(export_stratified_corpus_offset(
        45, 20_000, None, None, None,
    )));
    cases
}

pub fn realworld_cases() -> Vec<CorpusCase> {
    let mut out = Vec::new();
    for path in default_corpus_paths() {
        let corpus = load_corpus(&path).expect("load realworld shard");
        for case in corpus.cases {
            if case.status != CaseStatus::Active || !case.oracle_check {
                continue;
            }
            let base = CorpusCase {
                id: case.id.clone(),
                topic: "realworld".to_owned(),
                input: case.input.clone(),
                target_var: case.target_var.clone(),
                system_vars: case.system_vars.clone(),
                area_mode: case.area_mode,
                deriv_order: case.deriv_order,
                allow_complex: case.allow_complex,
                analysis_mode: case.analysis_mode.clone(),
                method: case.method.clone(),
            };
            out.push(base.clone());
            for method in &case.required_alternatives {
                let mut forced = base.clone();
                forced.id = format!("{}::alt::{method}", case.id);
                forced.method = Some(method.clone());
                out.push(forced);
            }
        }
    }
    out
}
