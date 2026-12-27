mod support;
use serde_json::json;
use support::{Client, Result};

#[test]
fn explicit_variables_select_a_complete_affine_claim_and_constrain_its_replay() -> Result {
    let mut c = Client::new()?;
    let expr = r"\begin{cases}2x+y=3\\4x+2y=6\end{cases}";
    let answer = c.call(
        "solve",
        json!({"expression":expr,"variables":["x","y"],"detail":"proof"}),
    )?;
    assert_eq!(answer["status"], "certified");
    assert_eq!(answer["complete"], true);
    assert_eq!(answer["claim"]["variables"], json!(["x", "y"]));
    assert_eq!(answer["space"]["origin"], json!([r"\frac{3}{2}", "0"]));
    assert_eq!(
        answer["space"]["directions"],
        json!([[r"-\frac{1}{2}", "1"]])
    );
    assert_eq!(answer["space"]["free_indices"], json!([1]));
    let mut req = answer["claim"].clone();
    assert_eq!(req["interpretation"], "school");
    req["certificate"] = answer["certificate"].clone();
    let replay = c.call("verify_certificate", req.clone())?;
    assert_eq!(replay["space"], answer["space"]);
    for (key, value) in [
        ("variables", json!(["y", "x"])),
        ("goal", json!("strict")),
        ("assumptions", json!(["x>0"])),
        ("right", json!("y=4")),
        ("variable", json!("x")),
        ("left", json!("x=y")),
    ] {
        let mut bad = req.clone();
        bad[key] = value;
        c.invoke("verify_certificate", bad, true)?;
    }
    req["certificate"]["report"]["directions"][0][1] = json!("0");
    c.invoke("verify_certificate", req, true)?;
    Ok(())
}

#[test]
fn matrix_input_is_opt_in_and_no_dimension_is_silently_discarded() -> Result {
    let mut c = Client::new()?;
    let expr = r"\begin{pmatrix}0&1&3\\0&1&4\end{pmatrix}";
    let input = json!({"expression":expr,"variables":["a","b"]});
    let empty = c.call("solve", input.clone())?;
    assert_eq!(empty["solutions"], r"\varnothing");
    assert_eq!(empty["space"]["kind"], "empty");
    assert!(empty.get("certificate").is_none());
    c.invoke("solve", json!({"expression":expr}), true)?;
    for vars in [
        json!([]),
        json!(["a"]),
        json!(["x", "x"]),
        json!(["x", 2]),
        json!("x,y"),
        json!(["u+v", "v"]),
    ] {
        c.invoke("solve", json!({"expression":expr,"variables":vars}), true)?;
    }
    let ans = c.call("solve", json!({"expression":"x=2"}))?;
    assert_eq!(ans["solutions"], r"\{2\}");
    Ok(())
}
