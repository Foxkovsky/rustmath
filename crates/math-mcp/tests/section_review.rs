mod support;
use serde_json::{Value, json};
use support::{Client, Result};

fn restricted(mut args: Value) -> Value {
    args["section"] = json!("xy=0");
    args["variables"] = json!(["x", "y"]);
    args["detail"] = json!("proof");
    args["review"] = json!("repair");
    args
}

fn replay(c: &mut Client, v: &Value, status: &str) -> Result {
    let mut args = v["claim"].clone();
    assert_eq!(args["variables"], json!(["x", "y"]));
    assert_eq!(args["section"], r"x \cdot y = 0");
    args["certificate"] = v["certificate"].clone();
    let result = c.call("verify_certificate", args.clone())?;
    assert_eq!(result["status"], status);
    args["section"] = json!("y=0");
    c.invoke("verify_certificate", args, true)?;
    Ok(())
}

#[test]
fn the_claim_and_reason_have_distinct_verdicts_on_a_system() -> Result {
    let mut c = Client::new()?;
    let args = restricted(
        json!({"left":"x=0","right":"x^2=0","goal":"solutions","reason":{"rule":"multiply","factor":"x"}}),
    );
    let r = c.call("verify_step", args)?;
    assert_eq!(r["accepted"], false);
    assert_eq!(r["claim_status"], "certified");
    assert_eq!(r["status"], "rejected");
    assert_eq!(r["reason_status"], "unmet_condition");
    assert_eq!(r["diagnosis"]["obligation"], "nonzero_factor");
    let w = &r["diagnosis"]["witness"];
    assert_eq!(w["variables"], json!(["x", "y"]));
    assert!(w["chart"].is_u64());
    assert_eq!(w["coordinates"][0], "0");
    replay(&mut c, &r, "certified")?;
    let proof = &r["obligations"][0]["check"];
    assert_eq!(proof["counterexample"]["coordinates"], w["coordinates"]);
    replay(&mut c, proof, "disproved")?;
    assert_eq!(r["repair"]["change"], "replace_reason");
    let fixed = &r["repair"]["verification"];
    assert_eq!(fixed["accepted"], true);
    replay(&mut c, fixed, "certified")?;
    Ok(())
}

#[test]
fn replay_scope_covers_parent_and_terminal_answer_separately() -> Result {
    let mut c = Client::new()?;
    let args = restricted(json!({"start":"x+y=1","answer":r"x=1\lor y=1","steps":[
        {"kind":"step","from":0,"when":"x=1","to":"y=0"}
    ]}));
    let r = c.call("verify_chain", args.clone())?;
    assert_eq!(r["first_issue"], json!({"kind":"missing_case","parent":0}));
    assert_eq!(r["diagnosis"]["witness"]["coordinates"], json!(["0", "1"]));
    replay(&mut c, &r["cases"][0]["coverage"], "disproved")?;
    replay(&mut c, &r["endpoint"], "certified")?;
    replay(&mut c, &r["assembly"], "disproved")?;
    assert!(r["endpoint"]["claim"].get("assumptions").is_none());
    assert_eq!(r["repair"]["change"], "add_case");
    let fixed = &r["repair"]["verification"];
    assert_eq!(fixed["accepted"], true);
    replay(&mut c, &fixed["cases"][0]["coverage"], "certified")?;
    for v in fixed["steps"].as_array().ok_or("no steps")? {
        replay(&mut c, v, "certified")?;
        assert!(v["claim"]["assumptions"].is_array());
    }
    let mut q = args;
    q["steps"] = r["repair"]["chain"]["steps"].clone();
    q["detail"] = json!("minimal");
    let clean = c.call("verify_chain", q)?;
    assert_eq!(clean["accepted"], true);
    assert!(clean.get("steps").is_none() && clean.get("repair").is_none());
    assert_eq!(clean["endpoint"]["claim"]["variables"], json!(["x", "y"]));
    Ok(())
}

#[test]
fn a_guard_is_checked_against_all_components() -> Result {
    let mut c = Client::new()?;
    let mut q = restricted(json!({"left":"x/x","right":"1"}));
    let d = c.call("verify_step", q.clone())?;
    let fix = &d["repair"];
    assert_eq!(fix["change"], "restore_domain");
    let checked = &fix["verification"];
    replay(&mut c, &checked["domain_check"], "certified")?;
    replay(&mut c, &checked["value_check"], "certified")?;
    q.as_object_mut().ok_or("missing request")?.remove("review");
    q["guards"] = fix["guards"].clone();
    let r = c.call("transform", q.clone())?;
    assert_eq!(r["status"], "certified");
    assert_eq!(r["value"], "1");
    q["guards"] = json!(["x>0"]);
    let bad = c.call("transform", q)?;
    assert_eq!(bad["status"], "disproved");
    assert!(bad["value"].is_null());
    replay(&mut c, &bad["domain_check"], "disproved")?;
    Ok(())
}

#[test]
fn undefined_points_missing_scopes_and_unbound_variables_fail_closed() -> Result {
    let mut c = Client::new()?;
    for (name, mut a) in [
        ("verify_step", json!({"left":"x","right":"x"})),
        (
            "verify_chain",
            json!({"start":"x=1","steps":[{"kind":"step","from":0,"to":"x=1"}]}),
        ),
        ("transform", json!({"left":"x","right":"x"})),
    ] {
        a["variables"] = json!(["x", "y"]);
        c.invoke(name, a.clone(), true)?;
        a["section"] = json!("xy=0");
        a["variable"] = json!("x");
        c.invoke(name, a.clone(), true)?;
        a.as_object_mut().ok_or("no map")?.remove("variable");
        a["variables"] = json!(["x", "z"]);
        c.invoke(name, a, true)?;
    }
    let q = restricted(json!({"left":"1/x","right":"1/y","goal":"common"}));
    let r = c.call("verify_step", q)?;
    assert_eq!(r["status"], "unknown");
    assert_eq!(r["diagnosis"]["issue"], "unresolved");
    assert_eq!(r["repair"]["status"], "no_verified_repair");
    Ok(())
}
