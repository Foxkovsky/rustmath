mod support;
use serde_json::{Value, json};
use support::{Client, Result};

fn with_line(mut args: Value) -> Value {
    args["affine"] = json!("x+y=1");
    args["variables"] = json!(["x", "y"]);
    args["detail"] = json!("proof");
    args["include"] = json!(["cells"]);
    args
}

#[test]
fn an_affine_question_round_trips_as_one_expanded_claim() -> Result {
    let mut c = Client::new()?;
    for (name, args, goal, status) in [
        ("solve", json!({"expression":"xy=0"}), "solve", "certified"),
        ("analyze", json!({"expression":"xy"}), "sign", "certified"),
        (
            "analyze",
            json!({"expression":"xy","goal":"bounds","assumptions":[r"x\ge0",r"y\ge0",r"x\ne y"]}),
            "bounds",
            "certified",
        ),
        (
            "check_equivalence",
            json!({"left":"x","right":"1-y"}),
            "strict",
            "certified",
        ),
        (
            "find_counterexample",
            json!({"left":"x=0","right":"x^2/x=0","goal":"solutions"}),
            "solutions",
            "disproved",
        ),
    ] {
        let r = c.call(name, with_line(args))?;
        assert_eq!(r["status"], status);
        assert_eq!(r["claim"]["goal"], goal);
        assert_eq!(r["claim"]["variables"], json!(["x", "y"]));
        assert_eq!(r["coordinate"], "y");
        assert_eq!(r["space"]["free_indices"], json!([1]));
        assert!(r["cells"].is_array());
        match goal {
            "solve" => assert_eq!(r["solution_points"], json!([["1", "0"], ["0", "1"]])),
            "bounds" => {
                assert_eq!(r["minimizer_points"], json!([["1", "0"], ["0", "1"]]));
                assert_eq!(r["maximizer_points"], json!([]));
                assert_eq!(r["supremum"]["attained"], false);
            }
            "solutions" => assert_eq!(r["counterexample"]["coordinates"], json!(["0", "1"])),
            _ => {}
        }
        let mut request = r["claim"].clone();
        request["certificate"] = r["certificate"].clone();
        let checked = c.call("verify_certificate", request.clone())?;
        for key in [
            "claim",
            "space",
            "coordinate",
            "status",
            "domain",
            "solutions",
            "counterexample",
            "supremum",
        ] {
            assert_eq!(checked[key], r[key], "{name} {key}");
        }
        request["affine"] = json!("x+y=2");
        c.invoke("verify_certificate", request, true)?;
    }
    Ok(())
}

#[test]
fn incomplete_or_ambiguous_envelopes_never_select_the_scalar_or_matrix_path() -> Result {
    let mut c = Client::new()?;
    let r = c.call("solve", with_line(json!({"expression":"x=0"})))?;
    assert_eq!(r["solution_points"], json!([["0", "1"]]));
    let mut req = r["claim"].clone();
    req["certificate"] = r["certificate"].clone();
    for (key, value) in [
        ("variable", json!("x")),
        ("variables", json!(["y", "x"])),
        ("affine", json!("")),
        ("right", json!("1")),
        ("at", json!("0")),
        ("goal", json!("sign")),
        ("assumptions", json!(["x>0"])),
        ("left", json!("y=0")),
    ] {
        let mut bad = req.clone();
        bad[key] = value;
        c.invoke("verify_certificate", bad, true)?;
    }
    req["certificate"]["space"]["directions"][0][0] = json!("0");
    c.invoke("verify_certificate", req, true)?;
    for (name, args) in [
        ("solve", json!({"expression":"x=0","affine":"x=1"})),
        ("analyze", json!({"expression":"x","variables":["x"]})),
        (
            "check_equivalence",
            json!({"left":"x","right":"1","variables":["x"]}),
        ),
        (
            "analyze",
            with_line(json!({"expression":"x","goal":"analysis"})),
        ),
        (
            "solve",
            with_line(json!({"expression":"x=0","variable":"x"})),
        ),
        (
            "solve",
            with_line(json!({"expression":"x=0","assumptions":["z=1"]})),
        ),
    ] {
        c.invoke(name, args, true)?;
    }
    Ok(())
}

#[test]
fn minimal_counterexample_retains_the_original_nonrational_point() -> Result {
    let mut c = Client::new()?;
    let out=c.call("find_counterexample",json!({"left":"(x^3-2)/(x^3-2)","right":"1","variables":["x","y"],"affine":"x+y=0","detail":"minimal"}))?;
    assert_eq!(out["status"], "disproved");
    assert!(out.get("certificate").is_none());
    for (i, expected) in ["2", "-2"].into_iter().enumerate() {
        let x = &out["counterexample"]["coordinates"][i];
        let image = c.call("evaluate", json!({"expression":"x^3","at":x}))?;
        assert_eq!(image["value"], expected);
    }
    Ok(())
}
