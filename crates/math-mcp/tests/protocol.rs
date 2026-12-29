mod support;
use serde_json::{Value, json};
use support::{Client, Result};

#[test]
fn discovery_and_handshake_share_the_native_tool_set() -> Result {
    let mut c = Client::new()?;
    let unsupported=c.request("server/discover",json!({"_meta":{
        "io.modelcontextprotocol/protocolVersion":"2099-01-01","io.modelcontextprotocol/clientCapabilities":{}}}))?;
    assert_eq!(unsupported["error"]["code"], -32022);
    let no_client = c.request(
        "tools/list",
        json!({"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28"}}),
    )?;
    assert_eq!(no_client["error"]["code"], -32602);
    let discovery = c.modern("server/discover", json!({}))?;
    assert_eq!(discovery["result"]["supportedVersions"][0], "2026-07-28");
    let list = c.modern("tools/list", json!({}))?;
    for response in [&discovery, &list] {
        assert_eq!(response["result"]["cacheScope"], "public");
        assert!(response["result"]["ttlMs"].as_u64().is_some_and(|n| n > 0));
    }
    let tools = list["result"]["tools"].as_array().ok_or("no tool list")?;
    let info = c.call("capabilities", json!({}))?;
    assert_eq!(info["input"], "latex");
    for (i, t) in tools.iter().enumerate() {
        assert_eq!(t["name"], info["tools"][i]);
        assert_eq!(t["inputSchema"]["type"], "object");
        assert_eq!(t["inputSchema"]["additionalProperties"], false);
    }
    for example in info["examples"].as_array().ok_or("no examples")? {
        c.call(
            example["name"].as_str().ok_or("no name")?,
            example["arguments"].clone(),
        )?;
    }
    for version in ["2025-11-25", "2025-06-18"] {
        let mut legacy = Client::new()?;
        let init = legacy.request(
            "initialize",
            json!({"protocolVersion":version,
            "capabilities":{},"clientInfo":{"name":"check","version":"1"}}),
        )?;
        assert_eq!(init["result"]["protocolVersion"], version);
        legacy.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#)?;
        let same = legacy.request("tools/list", json!({}))?;
        assert_eq!(same["result"]["tools"], list["result"]["tools"]);
        let call = legacy.request(
            "tools/call",
            json!({"name":"solve","arguments":{"expression":"3x=6"}}),
        )?;
        assert_eq!(call["result"]["structuredContent"]["solutions"], r"\{2\}");
    }
    Ok(())
}

#[test]
fn strict_wire_validation_and_actionable_tool_errors() -> Result {
    let mut c = Client::new()?;
    for invalid in [
        r#"{"jsonrpc":"2.0","id":1,"id":2,"method":"ping"}"#,
        r#"{"jsonrpc":"2.0","\u0069d":2,"id":3,"method":"ping"}"#,
        "{",
    ] {
        c.send(invalid)?;
        assert_eq!(c.receive()?["error"]["code"], -32700);
    }
    c.send(r#"{"jsonrpc":"2.0","method":"ping","id":null}"#)?;
    assert_eq!(c.receive()?["error"]["code"], -32600);
    c.send(r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}}"#)?;
    assert_eq!(
        c.modern("does/not/exist", json!({}))?["error"]["code"],
        -32601
    );
    assert_eq!(
        c.modern("tools/call", json!({"name":"unknown"}))?["error"]["code"],
        -32602
    );
    for args in [
        json!({"expression":"1=1","format":"text"}),
        json!({"expression":1}),
        json!({}),
    ] {
        assert_eq!(c.invoke("solve", args, true)?["code"], "invalid_request");
    }
    let ambiguous = c.invoke("parse", json!({"expression":"f(x)"}), true)?;
    assert_eq!(ambiguous["code"], "ambiguous_latex");
    assert_eq!(ambiguous["span"]["unit"], "utf8_byte");
    let parsed = c.call(
        "parse",
        json!({"expression":"f(x)","interpretation":"programmable"}),
    )?;
    assert_eq!(parsed["status"], "ok");
    let exhausted = c.invoke("solve", json!({"expression":"x^2=1","operations":3}), true)?;
    assert_eq!(exhausted["code"], "operations");
    assert_eq!(exhausted["status"], "unknown");
    assert_eq!(
        c.call("solve", json!({"expression":"x=0"}))?["status"],
        "certified"
    );
    Ok(())
}

#[test]
fn the_claim_is_supplied_independently_for_replay() -> Result {
    let mut c = Client::new()?;
    let result = c.call("solve", json!({"expression":"x^2-5x+6=0","detail":"proof"}))?;
    assert_eq!(result["solutions"], r"\{2,3\}");
    let cert = &result["certificate"];
    let mut args = json!({"left":"x^2-5x+6=0","goal":"solve","certificate":cert});
    let replay = c.call("verify_certificate", args.clone())?;
    assert_eq!(replay["solutions"], result["solutions"]);
    args["left"] = json!("x^2-5x+7=0");
    assert_eq!(
        c.invoke("verify_certificate", args.clone(), true)?["code"],
        "rejected_evidence"
    );
    args["left"] = json!("x^2-5x+6=0");
    args["certificate"]["report"]["cells"][1]["left"] = json!("false");
    assert_eq!(
        c.invoke("verify_certificate", args, true)?["code"],
        "rejected_evidence"
    );
    Ok(())
}

#[test]
fn reports_separate_theorem_status_reason_and_open_obligations() -> Result {
    let mut c = Client::new()?;
    let audit = c.call(
        "verify_step",
        json!({"left":"x=0","right":"x^2=0","goal":"solutions",
        "reason":{"rule":"multiply","factor":"x"}}),
    )?;
    assert_eq!(audit["claim_status"], "certified");
    assert_eq!(audit["accepted"], false);
    assert_eq!(audit["status"], "rejected");
    assert_eq!(
        audit["obligations"][0]["check"]["counterexample"]["point"],
        "0"
    );
    let args = json!({"left":r"\sqrt{x+2}=x","right":"x+2=x^2","goal":"implies","reason":{"rule":"square"}});
    let forward = c.call("verify_step", args)?;
    assert_eq!(forward["needs_reverse_check"], true);
    assert_eq!(forward["extra"], r"\{-1\}");
    let bad = json!({"start":"x^2=x","steps":[{"kind":"step","from":0,"to":"x=1"},
        {"kind":"step","from":1,"to":r"x=0\lor x=1"}]});
    let tree = c.call("verify_chain", bad)?;
    assert_eq!(tree["endpoint"]["status"], "certified");
    assert_eq!(tree["first_issue"]["node"], 1);
    assert_eq!(tree["steps"][1]["blocked_by"], 1);
    assert_eq!(tree["accepted"], false);
    let bad_reason = json!({"left":"x=x","right":"x=x","reason":{"rule":"identity","divisor":"x"}});
    assert_eq!(
        c.invoke("verify_step", bad_reason, true)?["code"],
        "invalid_request"
    );
    Ok(())
}

#[test]
fn algebra_tools_preserve_domain_and_expose_exact_witnesses() -> Result {
    let mut c = Client::new()?;
    let f = r"\frac{x^2-1}{x-1}";
    let reduced = c.call("simplify", json!({"expression":f}))?;
    assert_eq!(reduced["value"], "x + 1");
    assert_eq!(reduced["guards"], json!([r"x - 1 \ne 0"]));
    let lost = c.call("transform", json!({"left":f,"right":"x+1"}))?;
    assert_eq!(lost["status"], "disproved");
    let present = c.call(
        "transform",
        json!({"left":f,"right":"x+1","guards":[r"x\ne 1"]}),
    )?;
    assert_eq!(present["status"], "certified");
    let result = c.call(
        "find_counterexample",
        json!({"left":f,"right":"x+1","include":["cells","usage"]}),
    )?;
    assert_eq!(result["counterexample"]["point"], "1");
    assert_eq!(result["counterexample"]["left"], "undefined");
    assert!(result["cells"].is_array() && result["usage"]["operations"].is_number());
    let sign = c.call("analyze", json!({"expression":"x^2-2","detail":"minimal"}))?;
    assert_eq!(sign["signs"]["negative"], r"(-\sqrt{2},\sqrt{2})");
    Ok(())
}

fn session(c: &mut Client, args: Value) -> Result<Value> {
    c.call("session", args)
}
#[test]
fn snapshots_forks_and_stateless_calls_do_not_leak_assumptions() -> Result {
    let mut c = Client::new()?;
    let parent = session(&mut c, json!({"action":"open"}))?["session"].clone();
    let snap = session(&mut c, json!({"action":"snapshot","session":parent}))?["snapshot"].clone();
    let child = session(&mut c, json!({"action":"fork","snapshot":snap}))?["session"].clone();
    assert_ne!(parent, child);
    session(
        &mut c,
        json!({"action":"assume","session":child,"assumptions":[r"x\ne 0"]}),
    )?;
    let query = json!({"left":r"\frac{x}{x}","right":"1"});
    for (id, status) in [(&parent, "disproved"), (&child, "certified")] {
        let mut q = query.clone();
        q["session"] = id.clone();
        assert_eq!(c.call("check_equivalence", q)?["status"], status);
    }
    assert_eq!(c.call("check_equivalence", query)?["status"], "disproved");
    let error = json!({"action":"assume","session":child,"assumptions":["x>1","x"]});
    c.invoke("session", error, true)?;
    let saved = session(&mut c, json!({"action":"inspect","session":child}))?;
    assert_eq!(saved["assumptions"], json!([r"x \ne 0"]));
    let restored = session(
        &mut c,
        json!({"action":"restore","session":child,"snapshot":snap}),
    )?;
    assert_eq!(restored["assumptions"], json!([]));
    session(&mut c, json!({"action":"close","session":child}))?;
    c.invoke("session", json!({"action":"inspect","session":child}), true)?;
    session(&mut c, json!({"action":"close","snapshot":snap}))?;
    session(&mut c, json!({"action":"close","session":parent}))?;
    Ok(())
}

#[test]
fn diagnostics_and_repair_are_separate_from_acceptance() -> Result {
    let mut c = Client::new()?;
    let mut args = json!({"left":"x^2=x", "right":"x=1", "goal":"solutions","review":"diagnose"});
    let result = c.call("verify_step", args.clone())?;
    assert_eq!(result["accepted"], false);
    assert_eq!(result["diagnosis"]["issue"], "lost_solutions");
    assert_eq!(result["diagnosis"]["witness"]["point"], "0");
    assert!(result.get("repair").is_none());
    args["review"] = json!("repair");
    let result = c.call("verify_step", args.clone())?;
    assert_eq!(result["accepted"], false);
    let patch = &result["repair"];
    assert_eq!(patch["verification"]["accepted"], true);
    args["right"] = patch["right"].clone();
    args["reason"] = patch["reason"].clone();
    let replay = c.call("verify_step", args)?;
    assert_eq!(replay["accepted"], true);
    assert!(replay.get("repair").is_none());

    let q = json!({"left":r"\frac{x^2-1}{x-1}","right":"x+1","review":"repair","detail":"proof"});
    let r = c.call("verify_step", q)?;
    assert_eq!(r["repair"]["change"], "restore_domain");
    assert!(r["repair"]["verification"]["domain_check"]["certificate"].is_object());
    let d = c.call(
        "verify_step",
        json!({"left":"x","right":"x+1","review":"repair"}),
    )?;
    assert_eq!(d["repair"]["status"], "no_verified_repair");
    Ok(())
}

#[test]
fn recheck_the_repaired_graph_as_a_fresh_request() -> Result {
    let mut c = Client::new()?;
    let chain = json!({"start":"x^2=1","steps":[{"kind":"step","from":0,"when":"x>0","to":"x=1"}],"review":"repair"});
    let r = c.call("verify_chain", chain)?;
    assert_eq!(r["accepted"], false);
    assert_eq!(r["diagnosis"]["issue"], "missing_case");
    assert_eq!(r["repair"]["verification"]["accepted"], true);
    let direct = c.call("verify_chain", r["repair"]["chain"].clone())?;
    assert_eq!(direct["accepted"], true);
    assert_eq!(direct["step_count"], 2);
    Ok(())
}

#[test]
fn derivative_domain_and_value_can_be_replayed_independently() -> Result {
    let mut c = Client::new()?;
    let f = r"\frac{x^3}{x}";
    let data = c.call("differentiate", json!({"expression":f,"detail":"proof"}))?;
    assert_eq!(data["goal"], "derivative");
    assert_eq!(data["value"], r"2 \cdot x");
    assert_eq!(data["domain"], r"(-\infty,0) \cup (0,\infty)");
    for key in ["domain_check", "value_check"] {
        let mut args = data[key]["claim"].clone();
        args["certificate"] = data[key]["certificate"].clone();
        let replay = c.call("verify_certificate", args)?;
        assert_eq!(replay["status"], "certified");
    }
    let raw = c.call("differentiate", json!({"expression":f,"candidate":"2x"}))?;
    assert_eq!(raw["status"], "disproved");
    let explicit = c.call(
        "differentiate",
        json!({"expression":f,"candidate":"2x","guards":[r"x\ne0"]}),
    )?;
    assert_eq!(explicit["status"], "certified");
    c.invoke(
        "differentiate",
        json!({"expression":"x","guards":["x>0"]}),
        true,
    )?;
    Ok(())
}

#[test]
fn checked_transcendental_families_roundtrip_over_stdio() -> Result {
    let mut c = Client::new()?;
    for (expr, domain, solutions) in [
        (r"x^{x^2-4}=1", r"(0,\infty)", r"\{1,2\}"),
        (
            r"\log_{x^2} 2 + \log_x 2 = 3",
            r"(0,1) \cup (1,\infty)",
            r"\{\sqrt{2}\}",
        ),
        (
            r"\sqrt{1 + \log_2 x} + \sqrt{4\log_4 x - 2} = 4",
            r"[2,\infty)",
            r"\{8\}",
        ),
        (r"|2^x - 3| \le 1", r"\mathbb{R}", r"[1,2]"),
        (
            r"(2+\sqrt{3})^x + (2-\sqrt{3})^x = 4",
            r"\mathbb{R}",
            r"\{-1,1\}",
        ),
        (
            r"6^x - 4 \cdot 3^x - 3 \cdot 2^x + 12 = 0",
            r"\mathbb{R}",
            r"\{1,2\}",
        ),
        (
            r"\log_{2-\sqrt{3}} x \ge 1",
            r"(0,\infty)",
            r"(0,2-\sqrt{3}]",
        ),
        (
            r"2(\log_2 x)^2 - 3\log_2 x \cdot \log_2(3x-2) + (\log_2(3x-2))^2 = 0",
            r"(\frac{2}{3},\infty)",
            r"\{1,2\}",
        ),
    ] {
        let solved = c.call("solve", json!({"expression": expr, "detail": "proof"}))?;
        assert_eq!(solved["status"], "certified", "{expr}");
        assert_eq!(solved["domain"], domain, "{expr}");
        assert_eq!(solved["solutions"], solutions, "{expr}");
        let replay = c.call(
            "verify_certificate",
            json!({"left": expr, "goal": "solve", "certificate": solved["certificate"]}),
        )?;
        assert_eq!(replay["status"], "certified", "{expr}");
        assert_eq!(replay["solutions"], solutions, "{expr}");
    }
    Ok(())
}
