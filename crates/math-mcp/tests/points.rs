mod support;
use serde_json::json;
use support::{Client, Result};

#[test]
fn pass_exact_solutions_to_evaluation_and_replay_the_value() -> Result {
    let mut c = Client::new()?;
    let result = c.call(
        "solve",
        json!({"expression":"x^3=2","include":["solution_points"]}),
    )?;
    assert_eq!(result["solution_points"].as_array().map(Vec::len), Some(1));
    let at = &result["solution_points"][0];
    let evaluated = c.call(
        "evaluate",
        json!({"expression":"x^2","at":at,"detail":"proof"}),
    )?;
    assert_eq!(evaluated["status"], "certified");
    assert_eq!(evaluated["kind"], "value");
    assert_eq!(evaluated["claim"]["goal"], "value");
    let squared = c.call(
        "evaluate",
        json!({"expression":"x^3","at":evaluated["exact"]}),
    )?;
    assert_eq!(squared["value"], "4");
    let mut req = evaluated["claim"].clone();
    req["certificate"] = evaluated["certificate"].clone();
    assert_eq!(
        c.call("verify_certificate", req.clone())?["exact"],
        evaluated["exact"]
    );
    for (field, val) in [
        ("variables", json!(["x"])),
        ("right", json!("1")),
        ("goal", json!("sign")),
        ("at", json!("2")),
        ("left", json!("x")),
        ("assumptions", json!(["x>1"])),
    ] {
        let mut bad = req.clone();
        bad[field] = val;
        c.invoke("verify_certificate", bad, true)?;
    }
    req.as_object_mut().ok_or("claim")?.remove("at");
    c.invoke("verify_certificate", req, true)?;
    Ok(())
}

#[test]
fn domain_and_premises_are_distinct_checked_outcomes() -> Result {
    let mut c = Client::new()?;
    for (at, kind) in [
        (r"\sqrt{2}", "undefined"),
        (r"-\sqrt{2}", "outside_assumptions"),
        ("2", "value"),
    ] {
        let v = c.call(
            "evaluate",
            json!({"expression":"(x^2-2)/(x^2-2)","at":at,"assumptions":["x>0"],"detail":"proof"}),
        )?;
        assert_eq!(v["status"], "certified");
        assert_eq!(v["kind"], kind);
        assert_eq!(v.get("value").is_some(), kind == "value");
        let mut req = v["claim"].clone();
        req["certificate"] = v["certificate"].clone();
        assert_eq!(c.call("verify_certificate", req)?["kind"], kind);
    }
    for at in [r"\operatorname{Root}(t^3-t,(-2,2))", "1/0", "y", ""] {
        c.invoke("evaluate", json!({"expression":"x^2","at":at}), true)?;
    }
    Ok(())
}

#[test]
fn an_empty_solution_set_differs_from_an_infinite_set() -> Result {
    let mut c = Client::new()?;
    for (expr, expected) in [("x^2=-1", json!([])), ("x=x", json!(null))] {
        let s = c.call("solve", json!({"expression":expr,"detail":"detailed"}))?;
        assert_eq!(s.get("solution_points"), Some(&expected));
    }
    Ok(())
}
