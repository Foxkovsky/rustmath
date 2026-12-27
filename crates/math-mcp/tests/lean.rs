mod support;

use serde_json::json;
use support::{Client, Result};

#[test]
fn export_is_distinct_from_replay_and_from_running_the_proof() -> Result {
    let mut c = Client::new()?;
    let request = json!({"left":"x^2-5x+6=0","goal":"solve","detail":"proof"});
    let generated = c.call("export_lean", request.clone())?;
    assert_eq!(generated["status"], "generated");
    assert_eq!(generated["lean_checked"], false);
    assert_eq!(generated["artifact"]["proposition"], "solution_set");
    assert_eq!(generated["artifact"]["scope"], "linearly_ordered_field");
    assert_eq!(generated["verification"]["status"], "certified");
    let source = generated["artifact"]["source"]
        .as_str()
        .ok_or("missing source")?;
    assert!(source.starts_with("import Std\n"));
    assert!(source.contains("#print axioms rustmath_result"));
    let mut replay = request;
    replay["certificate"] = generated["verification"]["certificate"].clone();
    let replayed = c.call("export_lean", replay.clone())?;
    assert_eq!(generated["artifact"], replayed["artifact"]);
    assert_eq!(generated["verification"], replayed["verification"]);
    replay["left"] = json!("x^2-5x+7=0");
    assert_eq!(
        c.invoke("export_lean", replay, true)?["code"],
        "rejected_evidence"
    );
    Ok(())
}

#[test]
fn a_refutation_exports_a_witness_and_unsupported_claims_do_not_export() -> Result {
    let mut c = Client::new()?;
    let refuted = c.call(
        "export_lean",
        json!({"left":"x/x","right":"1","goal":"strict"}),
    )?;
    assert_eq!(refuted["artifact"]["proposition"], "counterexample");
    assert_eq!(refuted["verification"]["status"], "disproved");
    let unknown = c.invoke("export_lean", json!({"left":"x^2=2","goal":"solve"}), true)?;
    assert_eq!(unknown["code"], "unsupported");
    assert!(unknown.get("artifact").is_none());
    Ok(())
}
