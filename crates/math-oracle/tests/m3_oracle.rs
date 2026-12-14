//! Offline SymPy 1.14.0 differential gate for the curated M3 calculus corpus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use std::collections::BTreeMap;

use math_oracle::run_cases;

const TOPICS: [&str; 7] = [
    "trigonometry",
    "derivatives",
    "higher_derivatives",
    "limits",
    "indefinite_integrals",
    "definite_improper_integrals",
    "area_under_curve",
];

fn topic_counts() -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for case in common::curated_m3() {
        *counts.entry(case.topic).or_insert(0) += 1;
    }
    counts
}

#[test]
fn m3_corpus_covers_every_calculus_topic() {
    let counts = topic_counts();
    let total: usize = counts.values().sum();
    assert!(total >= 56, "expected >= 56 curated M3 cases, got {total}");
    for topic in TOPICS {
        let count = counts.get(topic).copied().unwrap_or(0);
        assert!(count >= 8, "topic {topic} has only {count} cases");
    }
    assert_eq!(counts.len(), TOPICS.len(), "unexpected topic in M3 corpus");
}

#[test]
fn m3_corpus_verifies_and_agrees_with_sympy() {
    let cases = common::curated_m3();
    let summary = run_cases(&cases).expect("M3 oracle run should succeed");
    assert!(
        summary.total >= 56,
        "expected >= 56 M3 corpus cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    println!(
        "m3 oracle: {}/{} cases agree with SymPy {}",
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
