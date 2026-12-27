mod support;

use serde_json::{Value, json};
use support::{Client, Result};

fn programmable(c: &mut Client) -> Result<Value> {
    let open = c.call(
        "session",
        json!({"action":"open","interpretation":"programmable"}),
    )?;
    assert_eq!(open["definitions"], json!([]));
    assert_eq!(open["revision"], 0);
    Ok(open["session"].clone())
}

#[test]
fn definitions_are_atomic_and_revision_checks_prevent_stale_calls() -> Result {
    let mut c = Client::new()?;
    let s = programmable(&mut c)?;
    for invalid in [
        json!({"action":"inspect","body":"2","session":s}),
        json!({"action":"define","signature":"f(t)","session":s}),
        json!({"action":"define","signature":"f(t,t)","session":s,"body":"1"}),
        json!({"action":"define","signature":"a","session":s,"body":"2","timing":"now"}),
    ] {
        c.invoke("session", invalid, true)?;
    }
    let define =
        json!({"action":"define","session":s,"signature":"f(t)","body":"t^2","if_revision":0});
    let changed = c.call("session", define.clone())?;
    assert_eq!(changed["revision"], 1);
    assert_eq!(changed["definitions"][0]["timing"], "captured");
    c.invoke("session", define, true)?;
    c.invoke(
        "evaluate",
        json!({"session":s,"expression":"f(2)","if_revision":0}),
        true,
    )?;
    let v = c.call(
        "evaluate",
        json!({"session":s,"expression":"f(2)","if_revision":1}),
    )?;
    assert_eq!(v["status"], "ok");
    assert_eq!(v["expansion"]["certified"], false);
    assert_eq!(v["expansion"]["bindings"], json!(["f"]));
    assert_eq!(v["result"]["status"], "certified");
    assert_eq!(v["result"]["value"], "4");
    let empty = c.call(
        "evaluate",
        json!({"interpretation":"programmable","expression":"f(2)"}),
    )?;
    assert_eq!(empty["result"]["status"], "not_checked");
    Ok(())
}

#[test]
fn snapshots_capture_recursive_and_lexical_definitions() -> Result {
    let mut c = Client::new()?;
    let s = programmable(&mut c)?;
    for (signature, body, timing) in [
        ("a", "2", "captured"),
        ("f(t)", "t+a", "delayed"),
        ("g(t)", "f(t)", "captured"),
        ("r(t)", r"\operatorname{if}(t=0,1,t\cdot r(t-1))", "delayed"),
    ] {
        c.call("session",json!({"action":"define","session":s,"signature":signature,"body":body,"timing":timing}))?;
    }
    let snap = c.call("session", json!({"session":s,"action":"snapshot"}))?["snapshot"].clone();
    c.call(
        "session",
        json!({"session":s,"action":"define","signature":"a","body":"3"}),
    )?;
    let e = c.call(
        "evaluate",
        json!({"session":s,"expression":r"\operatorname{list}(f(1),g(1),r(5))"}),
    )?;
    let values = &e["result"]["items"];
    assert_eq!(values[0]["value"], "4");
    assert_eq!(values[1]["value"], "3");
    assert_eq!(values[2]["value"], "120");
    let restored = c.call(
        "session",
        json!({"session":s,"action":"restore","snapshot":snap,"if_revision":5}),
    )?;
    assert_eq!(restored["revision"], 6);
    let after = c.call("evaluate", json!({"session":s,"expression":"f(1)"}))?;
    assert_eq!(after["result"]["value"], "3");
    let fork = c.call("session", json!({"snapshot":snap,"action":"fork"}))?["session"].clone();
    let preview = c.call("evaluate", json!({"session":fork,"expression":"g"}))?;
    assert_eq!(preview["expansion"]["contains_function"], true);
    assert_eq!(preview["result"]["status"], "not_checked");
    Ok(())
}

#[test]
fn replay_requires_the_expanded_statement_and_preserves_partial_domains() -> Result {
    let mut c = Client::new()?;
    let s = programmable(&mut c)?;
    c.call(
        "session",
        json!({"session":s,"action":"define","signature":"f(t)","body":"1"}),
    )?;
    let check = c.call(
        "solve",
        json!({"session":s,"expression":"f(1/x)=1","detail":"proof"}),
    )?;
    assert_eq!(check["solutions"], r"(-\infty,0) \cup (0,\infty)");
    assert_eq!(check["expansion"]["certified"], false);
    let mut replay = json!({"session":s,"left":check["claim"]["left"],"goal":"solve","certificate":check["certificate"]});
    let answer = c.call("verify_certificate", replay.clone())?;
    assert_eq!(answer["solutions"], check["solutions"]);
    replay["left"] = json!("f(1/x)=1");
    c.invoke("verify_certificate", replay, true)?;
    let result = c.call(
        "differentiate",
        json!({"session":s,"expression":"f(1/x)","detail":"minimal"}),
    )?;
    assert_eq!(result["value"], "0");
    assert_eq!(result["guards"], json!([r"x \ne 0"]));
    assert!(
        result["value_claim"]["left"]
            .as_str()
            .is_some_and(|s| s.contains("require"))
    );
    Ok(())
}

#[test]
fn structural_rules_never_claim_a_proof_for_the_edit() -> Result {
    let mut c = Client::new()?;
    let result = c.call(
        "evaluate",
        json!({
            "interpretation":"programmable",
            "expression":r"\operatorname{replace}(x,x,x+1)"
        }),
    )?;
    assert_eq!(result["expansion"]["rewrites"], 1);
    assert_eq!(result["expansion"]["certified"], false);
    assert_eq!(result["expansion"]["rule_status"], "not_checked");
    assert_eq!(result["result"]["value_claim"]["left"], "x + 1");
    let proof = c.call("transform", json!({"left":"x","right":"x+1"}))?;
    assert_eq!(proof["status"], "disproved");
    Ok(())
}
