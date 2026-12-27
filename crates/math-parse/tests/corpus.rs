//! Optional private evaluation data is a NUL-separated sequence of original
//! LaTeX strings. The test only checks interpretations the parser accepted.

use math_kernel::{Budget, Interpretation, Limits};
use math_parse::{latex, parse};
use std::collections::BTreeMap;

#[test]
#[ignore = "set RUSTMATH_LATEX_CORPUS to a local evaluation bank"]
fn replay_sources() -> Result<(), Box<dyn std::error::Error>> {
    let source = std::fs::read_to_string(std::env::var("RUSTMATH_LATEX_CORPUS")?)?;
    let mut broken = 0;
    for mode in [Interpretation::School, Interpretation::Programmable] {
        let mut counts = BTreeMap::new();
        for (i, s) in source.split_terminator('\0').enumerate() {
            let mut budget = Budget::new(Limits::BATCH);
            let expression = match parse(s, mode, &mut budget) {
                Err(e) => {
                    *counts.entry(e.message).or_insert(0) += 1;
                    continue;
                }
                Ok(parsed) => parsed.into_expr(),
            };
            let canonical = latex(&expression, &mut budget)?;
            let again = parse(&canonical, mode, &mut budget)?;
            if !expression.structural_eq(again.expr(), &mut budget)? {
                eprintln!("structure changed in record {i} ({mode:?})");
                broken += 1;
            }
            *counts.entry("accepted").or_insert(0) += 1;
        }
        eprintln!("{mode:?} {counts:?}");
    }
    assert_eq!(broken, 0);
    Ok(())
}
