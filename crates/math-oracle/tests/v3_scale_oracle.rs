//! Offline SymPy 1.14.0 differential gate scaling total oracle coverage past 12,000 cases.
//!
//! Cases are deterministically generated in memory via `seedgen::export` at disjoint seed
//! offsets (`10_000` and `20_000`) across all active `T0..T8` families.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use std::collections::BTreeSet;

use math_oracle::run_cases;

const V3_MIN_TOTAL: usize = 4_500;
const COMBINED_ORACLE_GATE: usize = 12_000;

#[test]
fn v3_scale_corpus_is_disjoint_and_pushes_total_past_12000() {
    let v3 = common::v3_scale();
    assert!(
        v3.len() >= V3_MIN_TOTAL,
        "expected >= {V3_MIN_TOTAL} v3 scale cases, got {}",
        v3.len()
    );
    let v3_ids: BTreeSet<&str> = v3.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(v3_ids.len(), v3.len(), "duplicate id in v3 scale corpus");

    let m5 = common::m5_stratified();
    let m5_ids: BTreeSet<&str> = m5.iter().map(|c| c.id.as_str()).collect();
    assert!(
        v3_ids.is_disjoint(&m5_ids),
        "v3 scale corpus must be disjoint from m5 stratified corpus"
    );

    let combined = common::curated_m1().len()
        + common::curated_m2().len()
        + common::curated_m3().len()
        + common::curated_m4().len()
        + common::seedgen_smoke().len()
        + m5.len()
        + common::realworld_cases().len()
        + v3.len();
    println!("combined SymPy oracle coverage: {combined} cases");
    assert!(
        combined >= COMBINED_ORACLE_GATE,
        "expected >= {COMBINED_ORACLE_GATE} total SymPy oracle cases, got {combined}"
    );
}

#[test]
fn v3_scale_cases_agree_with_sympy_1_14() {
    let cases = common::v3_scale();
    let summary = run_cases(&cases).expect("v3 scale oracle run should succeed");
    assert!(
        summary.total >= V3_MIN_TOTAL,
        "expected >= {V3_MIN_TOTAL} cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    println!(
        "v3 scale oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
    assert!(
        summary.disagreements.is_empty(),
        "expected zero unexplained disagreements, got {:?}",
        summary.disagreements
    );
}
