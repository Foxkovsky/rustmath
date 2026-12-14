//! Offline SymPy gate for the Steps-First real-world clean-room shards.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

mod common;

use math_oracle::run_cases;

#[test]
fn realworld_corpora_agree_with_sympy() {
    let cases = common::realworld_cases();
    assert!(!cases.is_empty(), "no active oracle cases found");
    let summary = run_cases(&cases).expect("real-world oracle run should succeed");
    assert_eq!(summary.sympy_version, "1.14.0");
    for disagreement in &summary.disagreements {
        eprintln!("disagreement {}: {}", disagreement.id, disagreement.detail);
    }
    assert!(
        summary.all_agreed(),
        "{} of {} cases disagreed",
        summary.disagreements.len(),
        summary.total
    );
    println!(
        "real-world oracle: {}/{} cases agree",
        summary.agreed, summary.total
    );
}
