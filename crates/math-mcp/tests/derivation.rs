mod support;
use serde_json::{Value, json};
use support::{Client, Result};

fn packet(v: &Value) -> Result<Value> {
    let p = &v["replay"];
    let mut call = p["claim"].clone();
    assert_eq!(call["goal"], "derivation");
    assert!(call.get("left").is_none());
    assert!(call.get("right").is_none());
    assert!(p["certificate"].is_object());
    call["certificate"] = p["certificate"].clone();
    Ok(call)
}

#[test]
fn the_replayed_error_is_a_successful_tool_call() -> Result {
    let mut c = Client::new()?;
    let args = json!({"left":"x^2=0","right":"x=0","goal":"solutions","reason":{"rule":"divide","divisor":"x"},
      "include":["derivation"],"review":"repair"});
    let r = c.call("verify_step", args)?;
    assert_eq!(r["accepted"], false);
    assert_eq!(r["claim_status"], "certified");
    assert!(r.get("certificate").is_none());
    let proof = packet(&r)?;
    assert_eq!(proof["submission"]["kind"], "step");
    assert_eq!(proof["variable"], "x");
    assert_eq!(proof["submission"]["reason"]["divisor"], "x");
    let v = c.call("verify_certificate", proof.clone())?;
    assert_eq!(v["certificate_valid"], true);
    assert_eq!(v["status"], "rejected");
    assert_eq!(v["accepted"], false);
    assert_eq!(v["reason_status"], "unmet_condition");
    let fixed = packet(&r["repair"]["verification"])?;
    assert_eq!(
        c.call("verify_certificate", fixed.clone())?["accepted"],
        true
    );
    let mut swap = proof;
    swap["certificate"] = fixed["certificate"].clone();
    c.invoke("verify_certificate", swap, true)?;
    Ok(())
}

#[test]
fn the_whole_chain_has_one_proof_even_on_a_union() -> Result {
    let mut c = Client::new()?;
    let q = json!({"start":"x+y=1","section":"xy=0","variables":["x","y"],
       "answer":r"x=1\lor y=1","steps":[{"kind":"step","from":0,"when":"x=1","to":"y=0"}],
       "detail":"proof","include":["derivation"],"review":"repair"});
    let d = c.call("verify_chain", q)?;
    assert!(d["endpoint"].get("certificate").is_none());
    assert!(d["steps"][0].get("replay").is_none());
    assert!(d["steps"][0].get("certificate").is_none());
    assert_eq!(d["first_issue"]["kind"], "missing_case");
    let bad = packet(&d)?;
    let good = packet(&d["repair"]["verification"])?;
    assert_eq!(bad["section"], r"x \cdot y = 0");
    assert_eq!(bad["variables"], json!(["x", "y"]));
    for (q, accepted) in [(&bad, false), (&good, true)] {
        assert_eq!(q["submission"]["kind"], "chain");
        let r = c.call("verify_certificate", q.clone())?;
        assert_eq!(r["certificate_valid"], true);
        assert_eq!(r["accepted"], accepted);
        assert_eq!(r["endpoint"]["status"], "certified");
    }
    let mut alt = good.clone();
    alt["section"] = json!("y=0");
    let mut edit = good.clone();
    edit["submission"]["steps"][0]["when"] = json!("x=2");
    let mut extra = good.clone();
    extra["left"] = json!("x+y=1");
    let mut removed = good.clone();
    removed["certificate"]["leaves"]
        .as_array_mut()
        .ok_or("no leaves")?
        .remove(1);
    let mut wrong = good.clone();
    wrong["goal"] = json!("solve");
    let mut overwrite = good.clone();
    overwrite["certificate"] = bad["certificate"].clone();
    for q in [alt, edit, extra, removed, wrong, overwrite] {
        c.invoke("verify_certificate", q, true)?;
    }
    Ok(())
}

#[test]
fn the_expanded_chain_replays_in_another_process() -> Result {
    let mut c = Client::new()?;
    let handle = c.call(
        "session",
        json!({"action":"open","interpretation":"programmable"}),
    )?["session"]
        .clone();
    c.call("session",json!({"action":"define","session":handle,"signature":"f(t)","body":"t+1","timing":"captured"}))?;
    let r=c.call("verify_chain",json!({"start":"f(x)=3","session":handle,
    "assumptions":["f(x)>0"],"steps":[{"kind":"step","from":0,"to":"x=2","reason":{"rule":"add","term":"-1"}}],
    "detail":"minimal","include":["derivation"]}))?;
    assert!(r.get("steps").is_none());
    let proof = packet(&r)?;
    assert_eq!(proof["interpretation"], "programmable");
    assert_eq!(proof["submission"]["start"], "x + 1 = 3");
    assert_eq!(proof["assumptions"], json!(["x + 1 > 0"]));
    drop(c);
    let mut fresh = Client::new()?;
    let v = fresh.call("verify_certificate", proof.clone())?;
    assert_eq!(v["accepted"], true);
    let mut other = proof;
    other["assumptions"] = json!(["x>0"]);
    fresh.invoke("verify_certificate", other, true)?;
    Ok(())
}

#[test]
fn omit_an_oversized_packet_without_losing_the_verdict() -> Result {
    let mut c = Client::new()?;
    let steps: Vec<_> = (0..60)
        .map(|from| json!({"kind":"step","from":from,"to":"x^2=2"}))
        .collect();
    let r = c.call(
        "verify_chain",
        json!({"start":"x^2=2","steps":steps,"include":["derivation"],"detail":"minimal"}),
    )?;
    assert_eq!(r["accepted"], true);
    assert_eq!(r["replay_omitted"], "size_limit");
    assert!(r.get("replay").is_none());
    Ok(())
}
