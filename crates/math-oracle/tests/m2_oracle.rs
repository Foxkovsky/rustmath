//! Offline SymPy 1.14.0 differential gate for the curated M2 corpus.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use std::collections::BTreeMap;

use math_oracle::run_cases;

const TOPICS: [&str; 15] = [
    "polynomials",
    "rational_expressions",
    "powers_logs",
    "higher_poly_equations",
    "rational_equations",
    "radical_equations",
    "exponential_equations",
    "logarithmic_equations",
    "absolute_equations",
    "linear_inequalities",
    "poly_inequalities",
    "rational_inequalities",
    "abs_inequalities",
    "transcendental_inequalities",
    "linear_systems",
];

fn topic_counts() -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for case in common::curated_m2() {
        *counts.entry(case.topic).or_insert(0) += 1;
    }
    counts
}

#[test]
fn m2_corpus_covers_every_topic() {
    let counts = topic_counts();
    for topic in TOPICS {
        let count = counts.get(topic).copied().unwrap_or(0);
        assert!(count >= 6, "topic {topic} has only {count} cases");
    }
    assert_eq!(counts.len(), TOPICS.len(), "unexpected topic in corpus");
}

#[test]
fn m2_corpus_verifies_and_agrees_with_sympy() {
    let cases = common::curated_m2();
    let summary = run_cases(&cases).expect("oracle run should succeed");
    assert!(
        summary.total >= 90,
        "expected at least 90 curated M2 regression cases, got {}",
        summary.total
    );
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    println!(
        "m2 oracle: {}/{} cases agree with SymPy {}",
        summary.agreed, summary.total, summary.sympy_version
    );
    assert!(
        summary.agreed * 100 >= summary.total * 98,
        "{} of {} cases agreed, expected at least 98%",
        summary.agreed,
        summary.total
    );
    assert!(
        summary.disagreements.is_empty(),
        "expected zero disagreements, got {:?}",
        summary.disagreements
    );
}
