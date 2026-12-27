mod support;
use serde_json::json;
use support::{Client, Result};

#[test]
fn check_and_replay_a_restricted_variation_table() -> Result {
    let mut c = Client::new()?;
    let result = c.call(
        "analyze",
        json!({
            "expression":"x+1/x","assumptions":["x>0"],"detail":"proof","include":["cells"]
        }),
    )?;
    assert_eq!(result["status"], "certified");
    assert_eq!(result["claim"]["goal"], "analysis");
    assert_eq!(result["intrinsic_poles"], r"\{0\}");
    assert_eq!(result["strict_local_minima"], r"\{1\}");
    assert_eq!(result["strict_local_maxima"], r"\varnothing");
    assert_eq!(
        result["variation"],
        json!([
            {"direction":"decreasing","interval":"(0,1]"},
            {"direction":"increasing","interval":r"[1,\infty)"}
        ])
    );
    assert_eq!(
        result["vertical_asymptotes"],
        json!([{"at":"0","left":null,"right":"positive"}])
    );
    assert_eq!(result["cells"], result["certificate"]["report"]["cells"]);
    assert_eq!(result["extension"]["polynomial_part"], json!(["0", "1"]));
    let mut req = result["claim"].clone();
    req["certificate"] = result["certificate"].clone();
    let replay = c.call("verify_certificate", req.clone())?;
    assert_eq!(replay["variation"], result["variation"]);
    for (field, val) in [
        ("goal", json!("sign")),
        ("right", json!("1")),
        ("at", json!("2")),
        ("variables", json!(["x"])),
        ("assumptions", json!(["x<0"])),
    ] {
        let mut bad = req.clone();
        bad[field] = val;
        c.invoke("verify_certificate", bad, true)?;
    }
    req["certificate"]["report"]["cells"][0]["derivative"] = json!("zero");
    c.invoke("verify_certificate", req, true)?;
    Ok(())
}

#[test]
fn request_a_sign_table_or_require_full_rational_analysis() -> Result {
    let mut c = Client::new()?;
    let sign = c.call("analyze", json!({"expression":"x^2-2","goal":"sign"}))?;
    assert_eq!(sign["claim"]["goal"], "sign");
    assert!(sign.get("variation").is_none());
    let radical = c.call("analyze", json!({"expression":r"\sqrt{x}"}))?;
    assert_eq!(radical["claim"]["goal"], "sign");
    assert_eq!(radical["domain"], r"[0,\infty)");
    for goal in ["analysis", "solve"] {
        c.invoke(
            "analyze",
            json!({"expression":r"\sqrt{x}","goal":goal}),
            true,
        )?;
    }
    Ok(())
}

#[test]
fn sharp_bounds_with_and_without_attainment() -> Result {
    let mut c = Client::new()?;
    let result = c.call(
        "analyze",
        json!({
            "expression":"x+1/x","assumptions":["x>0",r"x\ne 1"],
            "goal":"bounds","detail":"proof"
        }),
    )?;
    assert_eq!(result["status"], "certified");
    assert_eq!(result["claim"]["goal"], "bounds");
    assert_eq!(
        result["infimum"],
        json!({
            "kind":"finite","value":"2","exact":"2","attained":false,"optimizers":r"\varnothing"
        })
    );
    assert_eq!(result["supremum"], json!({"kind":"unbounded"}));
    let mut req = result["claim"].clone();
    req["certificate"] = result["certificate"].clone();
    let replay = c.call("verify_certificate", req.clone())?;
    assert_eq!(replay["infimum"], result["infimum"]);
    for (field, val) in [
        ("goal", json!("analysis")),
        ("right", json!("x")),
        ("at", json!("0")),
        ("assumptions", json!(["x>0"])),
        ("variables", json!(["x"])),
    ] {
        let mut bad = req.clone();
        bad[field] = val;
        c.invoke("verify_certificate", bad, true)?;
    }
    req["certificate"]["claim"]["infimum"]["value"]["value"] = json!("1");
    c.invoke("verify_certificate", req, true)?;
    let v = c.call("analyze", json!({"expression":"x^2+2/x^2","goal":"bounds"}))?;
    assert_eq!(v["infimum"]["attained"], true);
    let at = &v["infimum"]["exact"];
    let sq = c.call("evaluate", json!({"expression":"x^2","at":at}))?;
    assert_eq!(sq["value"], "8");
    Ok(())
}
