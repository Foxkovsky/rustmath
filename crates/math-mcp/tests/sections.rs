mod support;
use serde_json::{Value, json};
use support::{Client, Result};

fn with_line(mut args: Value) -> Value {
    args["section"] = json!("x+y=1");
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
        request["section"] = json!("x+y=2");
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
        ("section", json!("")),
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
    req["certificate"]["projection"]["space"]["directions"][0][0] = json!("0");
    c.invoke("verify_certificate", req, true)?;
    for (name, args) in [
        ("solve", json!({"expression":"x=0","section":"x=1"})),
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
    let out=c.call("find_counterexample",json!({"left":"(x^3-2)/(x^3-2)","right":"1","variables":["x","y"],"section":"x+y=0","detail":"minimal"}))?;
    assert_eq!(out["status"], "disproved");
    assert!(out.get("certificate").is_none());
    for (i, expected) in ["2", "-2"].into_iter().enumerate() {
        let x = &out["counterexample"]["coordinates"][i];
        let image = c.call("evaluate", json!({"expression":"x^3","at":x}))?;
        assert_eq!(image["value"], expected);
    }
    Ok(())
}

#[test]
fn graph_certificates_bind_each_original_row_and_lift_solutions() -> Result {
    let mut c = Client::new()?;
    let query = json!({
        "section":r"\begin{cases}z=(y^2-1)/(y-1)\\x^2=y\end{cases}",
        "variables":["y","x","z"], "expression":"z=5", "detail":"proof",
        "assumptions":["x<2"]
    });
    let r = c.call("solve", query.clone())?;
    assert_eq!(r["status"], "certified");
    assert_eq!(r["coordinate"], "x");
    assert_eq!(r["space"]["kind"], "graph");
    assert_eq!(r["solution_points"], json!([["4", "-2", "5"]]));
    assert_ne!(r["projection_domain"], r["admissible_domain"]);
    let mut request = r["claim"].clone();
    request["certificate"] = r["certificate"].clone();
    request["include"] = json!(["solution_points"]);
    let checked = c.call("verify_certificate", request.clone())?;
    for key in [
        "claim",
        "space",
        "coordinate",
        "solutions",
        "solution_points",
        "projection_domain",
        "admissible_domain",
        "domain",
    ] {
        assert_eq!(checked[key], r[key], "{key}");
    }
    for (field, val) in [
        ("coordinate", json!(0)),
        ("bindings", json!([])),
        ("untrusted_extra", json!("ignored")),
    ] {
        let mut bad = request.clone();
        bad["certificate"]["projection"][field] = val;
        c.invoke("verify_certificate", bad, true)?;
    }
    request["section"] = json!(r"\begin{cases}z=y+1\\x^2=y\end{cases}");
    c.invoke("verify_certificate", request, true)?;
    let mut no_root = query;
    no_root["expression"] = json!("z=2");
    assert_eq!(c.call("solve", no_root)?["solution_points"], json!([]));
    Ok(())
}

#[test]
fn a_rational_chart_can_have_a_sharp_bound_at_an_excluded_point() -> Result {
    let mut c = Client::new()?;
    let mut request = json!({
        "section":r"\begin{cases}y=2x/(1+x^2)\\z=1-xy\end{cases}",
        "variables":["x","y","z"],"assumptions":[r"y\ge0"],
        "expression":"3y+4z","goal":"bounds","detail":"proof"
    });
    let r = c.call("analyze", request.clone())?;
    assert_eq!(r["infimum"]["exact"], "-4");
    assert_eq!(r["minimizer_points"], json!([]));
    assert_eq!(r["supremum"]["exact"], "5");
    assert_eq!(
        r["maximizer_points"],
        json!([[r"\frac{1}{3}", r"\frac{3}{5}", r"\frac{4}{5}"]])
    );
    request["assumptions"] = json!([r"y\ge0", r"3z\ne 4y"]);
    let open = c.call("analyze", request)?;
    assert_eq!(open["supremum"]["exact"], "5");
    assert_eq!(open["supremum"]["attained"], false);
    assert_eq!(open["maximizer_points"], json!([]));
    Ok(())
}

#[test]
fn joint_elimination_replays_and_cannot_drop_a_singular_row() -> Result {
    let mut c = Client::new()?;
    let mut query = json!({
        "section":r"\begin{cases}xy=x\\(x-1)y=x-1\end{cases}",
        "variables":["x","y"], "expression":r"x\cdot(x-1)=0", "detail":"proof"
    });
    let r = c.call("solve", query.clone())?;
    assert_eq!(r["solution_points"], json!([["0", "1"], ["1", "1"]]));
    assert_eq!(r["space"]["definitions"], json!(["y=1"]));
    let mut request = r["claim"].clone();
    request["certificate"] = r["certificate"].clone();
    request["include"] = json!(["solution_points"]);
    assert_eq!(
        c.call("verify_certificate", request.clone())?["solution_points"],
        r["solution_points"]
    );
    for binding in [
        json!({"kind":"linear","column":1,"rows":[0]}),
        json!({"kind":"linear","column":1,"rows":[1]}),
        json!({"kind":"linear","column":1,"rows":[0,0]}),
        json!({"kind":"linear","column":0,"rows":[0,1]}),
        json!({"kind":"linear","column":1,"rows":[0,1],"solution":"1"}),
    ] {
        request["certificate"]["projection"]["bindings"][0] = binding;
        c.invoke("verify_certificate", request.clone(), true)?;
    }
    query["section"] = json!("xy=x");
    let union = c.call("solve", query)?;
    assert_eq!(union["status"], "certified");
    assert_eq!(union["charts"][1]["coordinate"], "y");
    assert_eq!(union["solution_points"], Value::Null);
    Ok(())
}

#[test]
fn the_expanded_claim_includes_the_exceptional_line() -> Result {
    let mut c = Client::new()?;
    for (name, args, want) in [
        (
            "find_counterexample",
            json!({"left":"x/x","right":"1"}),
            "disproved",
        ),
        (
            "check_equivalence",
            json!({"left":"x/x","right":"1","goal":"common"}),
            "certified",
        ),
        ("solve", json!({"expression":"x+y=1"}), "certified"),
        ("analyze", json!({"expression":"y-1"}), "certified"),
        (
            "analyze",
            json!({"goal":"bounds","expression":"x^2+y^2","assumptions":[r"y\ge1"]}),
            "certified",
        ),
    ] {
        let mut input = with_line(args);
        input["section"] = json!("xy=x");
        let r = c.call(name, input)?;
        assert_eq!(r["status"], want, "{r}");
        let charts = r["charts"].as_array().ok_or("no charts")?;
        assert_eq!(charts.len(), 2);
        for (local, key) in charts.iter().zip(["x", "y"]) {
            assert_eq!(local["coordinate"], key);
            assert!(local["points"].is_array());
            assert!(local["cells"].is_array());
        }
        assert!(r.get("coordinate").is_none());
        assert!(r.get("cells").is_none());
        match name {
            "solve" => assert_eq!(r["solution_points"], json!([["0", "1"]])),
            "find_counterexample" => {
                assert_eq!(r["counterexample"]["chart"], 1);
                assert_eq!(r["counterexample"]["coordinates"][0], "0");
            }
            "analyze" if r["claim"]["goal"] == "bounds" => {
                assert_eq!(r["infimum"]["attaining_charts"], json!([1]));
                assert_eq!(r["minimizer_points"], json!([["0", "1"]]));
            }
            _ => {}
        }
        replay_branches(&mut c, &r)?;
    }
    Ok(())
}

fn replay_branches(c: &mut Client, r: &Value) -> Result {
    let mut replay = r["claim"].clone();
    replay["certificate"] = r["certificate"].clone();
    replay["include"] = json!(["cells", "solution_points"]);
    let checked = c.call("verify_certificate", replay.clone())?;
    for key in [
        "charts",
        "status",
        "counterexample",
        "infimum",
        "solution_points",
        "minimizer_points",
    ] {
        assert_eq!(checked[key], r[key], "{key}");
    }
    replay["certificate"]["branches"] = json!([]);
    c.invoke("verify_certificate", replay, true)?;
    Ok(())
}

#[test]
fn product_evidence_recovers_all_lines_and_rejects_relabelled_siblings() -> Result {
    let mut c = Client::new()?;
    let request = json!({
        "section":"x y^2=x^3", "expression":"y=1", "variables":["x","y"],
        "detail":"proof", "include":["cells"]
    });
    let r = c.call("solve", request)?;
    let mut points = r["solution_points"]
        .as_array()
        .ok_or("missing points")?
        .clone();
    points.sort_by_key(Value::to_string);
    assert_eq!(
        Value::Array(points),
        json!([["-1", "1"], ["0", "1"], ["1", "1"]])
    );
    assert_eq!(r["charts"].as_array().map(Vec::len), Some(3));
    assert_eq!(
        r["certificate"]["branches"][0]["choice"],
        json!({"kind":"factor","index":1})
    );
    assert_eq!(
        r["certificate"]["branches"][1]["choice"],
        json!({"kind":"fiber","value":"0"})
    );
    replay_branches(&mut c, &r)?;
    let mut check = r["claim"].clone();
    check["certificate"] = r["certificate"].clone();
    check["certificate"]["branches"][0]["choice"]["index"] = json!(0);
    c.invoke("verify_certificate", check.clone(), true)?;
    check["certificate"] = r["certificate"].clone();
    check["certificate"]["splits"][0]["coefficient"]["numerator"] = json!(["1"]);
    c.invoke("verify_certificate", check, true)?;
    Ok(())
}

#[test]
fn a_separating_parameter_and_both_lifted_coordinates_survive_replay() -> Result {
    let mut c = Client::new()?;
    let r = c.call(
        "solve",
        json!({
            "section":r"\begin{cases}x^2+y^2=2\\x^2+2y^2=3\end{cases}",
            "variables":["x","y"],"expression":"xy>0","detail":"proof"
        }),
    )?;
    assert_eq!(r["space"]["kind"], "plane");
    assert_eq!(r["coordinate"], "t");
    assert_eq!(r["space"]["projection"], "t=x+2y");
    assert_eq!(r["solution_points"], json!([["-1", "-1"], ["1", "1"]]));
    let mut q = r["claim"].clone();
    q["certificate"] = r["certificate"].clone();
    q["include"] = json!(["solution_points"]);
    let checked = c.call("verify_certificate", q.clone())?;
    for key in [
        "space",
        "coordinate",
        "projection_domain",
        "solution_points",
    ] {
        assert_eq!(r[key], checked[key]);
    }
    for (k, v) in [
        ("eliminant", json!(["1"])),
        ("power", json!(0)),
        ("shear", json!(1)),
    ] {
        let mut bad = q.clone();
        bad["certificate"]["projection"]["proof"][k] = v;
        c.invoke("verify_certificate", bad, true)?;
    }
    Ok(())
}
