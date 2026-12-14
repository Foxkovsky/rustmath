//! Offline SymPy 1.14.0 differential gate for the M5 stratified corpus.
//!
//! Cases are generated deterministically in memory via `seedgen::export`.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use std::collections::{BTreeMap, BTreeSet};

use math_oracle::{CorpusCase, run_cases};

const REFERENCE_TOTAL: usize = 3_700;
const ALLOWED_KEYS: [&str; 10] = [
    "id",
    "topic",
    "input",
    "target_var",
    "system_vars",
    "area_mode",
    "deriv_order",
    "allow_complex",
    "analysis_mode",
    "method",
];

fn family_id(case: &CorpusCase) -> String {
    case.id
        .rsplitn(3, '_')
        .nth(2)
        .expect("family prefix")
        .trim_start_matches("seedgen_")
        .to_owned()
}

fn tier_of(case: &CorpusCase) -> &'static str {
    let family = family_id(case);
    if family.starts_with("m1_arith_") {
        "T0"
    } else if family.starts_with("m1_linear_") {
        "T1"
    } else if family.starts_with("m1_quad_") {
        "T2"
    } else if family.starts_with("m2_ineq_")
        || family.starts_with("m2_param_")
        || family.starts_with("m2_sys_")
    {
        "T4"
    } else if family.starts_with("m2_") {
        "T3"
    } else if family.starts_with("m3_trig_")
        || family.starts_with("m3_deriv_")
        || family.starts_with("m3_limit_")
    {
        "T5"
    } else if family.starts_with("m3_") {
        "T6"
    } else if family.starts_with("m4_") {
        "T7"
    } else {
        "T8"
    }
}

fn tier_counts(cases: &[CorpusCase]) -> BTreeMap<&'static str, usize> {
    let mut counts = BTreeMap::new();
    for case in cases {
        *counts.entry(tier_of(case)).or_insert(0) += 1;
    }
    counts
}

#[test]
fn m5_has_at_least_reference_total_cases() {
    let total = common::m5_stratified().len();
    assert!(
        total >= REFERENCE_TOTAL,
        "expected >= {REFERENCE_TOTAL} M5 cases, got {total}"
    );
    println!("m5 stratified corpus: {total} cases");
}

#[test]
fn m5_combined_corpus_exceeds_four_thousand_cases() {
    let combined = common::curated_m1().len()
        + common::curated_m2().len()
        + common::curated_m3().len()
        + common::curated_m4().len()
        + common::seedgen_smoke().len()
        + common::m5_stratified().len();
    assert!(
        combined >= 4_400,
        "expected >= 4400 combined M1-M5 cases, got {combined}"
    );
    println!("combined M1-M5 corpus: {combined} cases");
}

#[test]
fn curated_corpora_are_unchanged() {
    assert_eq!(common::curated_m1().len(), 32, "M1 regression corpus size");
    assert_eq!(common::curated_m2().len(), 90, "M2 regression corpus size");
    assert_eq!(common::curated_m3().len(), 56, "M3 regression corpus size");
    assert_eq!(common::curated_m4().len(), 56, "M4 regression corpus size");
    assert!(
        common::seedgen_smoke().len() >= 220,
        "seedgen smoke corpus shrunk unexpectedly"
    );
}

#[test]
fn m5_case_ids_are_unique() {
    let all = common::m5_stratified();
    let ids: BTreeSet<&str> = all.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(ids.len(), all.len(), "duplicate case id in M5 corpus");
}

#[test]
fn m5_covers_every_exportable_topic() {
    let all = common::m5_stratified();
    let topics: BTreeSet<&str> = all.iter().map(|c| c.topic.as_str()).collect();
    let expected: BTreeSet<&str> = [
        "arithmetic",
        "linear",
        "quadratic",
        "polynomials",
        "algebra_equations",
        "inequalities",
        "parametric",
        "systems",
        "trigonometry",
        "derivatives",
        "limits",
        "integrals",
        "area",
        "complex",
        "combinatorics",
        "matrices",
        "series",
        "conics",
        "functions",
        "odes",
        "stress",
    ]
    .into_iter()
    .collect();
    let missing: BTreeSet<&str> = expected.difference(&topics).copied().collect();
    assert_eq!(missing, ["parametric"].into_iter().collect::<BTreeSet<_>>());
    assert_eq!(topics.len(), 20, "unexpected topic set: {topics:?}");
}

#[test]
fn m5_covers_t0_through_t8_with_capped_easy_tiers() {
    let all = common::m5_stratified();
    let counts = tier_counts(&all);
    for tier in ["T0", "T1", "T2", "T3", "T4", "T5", "T6", "T7", "T8"] {
        assert!(counts.get(tier).copied().unwrap_or(0) > 0, "missing {tier}");
    }
    let easy: usize = ["T0", "T1", "T2"]
        .iter()
        .map(|tier| counts.get(tier).copied().unwrap_or(0))
        .sum();
    let total = all.len();
    assert!(easy <= 200, "easy tiers drowned the corpus: {easy} cases");
    assert!(
        easy * 10 < total,
        "easy tiers are more than 10% of the corpus: {easy}/{total}"
    );
    assert!(
        counts.get("T8").copied().unwrap_or(0) <= 175,
        "T8 stress stratum is not bounded"
    );
}

#[test]
fn m5_advanced_t7_stratum_is_well_represented() {
    let all = common::m5_stratified();
    let counts = tier_counts(&all);
    let t7 = counts.get("T7").copied().unwrap_or(0);
    assert!(t7 >= 1_000, "expected >= 1000 T7 cases, got {t7}");
}

#[test]
fn m5_cases_only_carry_planted_input_fields() {
    for case in common::m5_stratified() {
        let value = serde_json::to_value(&case).expect("serialize case");
        let object = value.as_object().expect("case object");
        for key in object.keys() {
            assert!(
                ALLOWED_KEYS.contains(&key.as_str()),
                "unexpected corpus field {key:?}"
            );
        }
        for forbidden in [
            "answer", "solution", "steps", "truth", "expected", "verified",
        ] {
            assert!(
                !object.contains_key(forbidden),
                "solver-derived field {forbidden} leaked into the corpus"
            );
        }
        assert!(!case.input.is_empty(), "empty input in {}", case.id);
    }
}

#[test]
fn m5_cases_agree_with_sympy_1_14() {
    let cases = common::m5_stratified();
    let summary = run_cases(&cases).expect("M5 stratified oracle run should succeed");
    assert!(
        summary.total >= REFERENCE_TOTAL,
        "expected >= {REFERENCE_TOTAL} cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    println!(
        "m5 oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
    assert!(
        summary.agreed * 100 >= summary.total * 98,
        "{} of {} cases agreed, expected >= 98%",
        summary.agreed,
        summary.total
    );
    assert!(
        summary.disagreements.is_empty(),
        "expected zero unexplained disagreements, got {:?}",
        summary.disagreements
    );
}
