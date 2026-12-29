//! Replay must consume independently checkable images of positive roots.
use rustmath::{Query, Session, Status};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;
use serde_json::{Value, json};

#[test]
fn positive_root_images_require_checked_evidence() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let checked = s.solve(r"x^{2/3}-3x^{1/3}+2\ge 0", b)?;
    assert_eq!(checked.conclusion().status, Status::Certified);
    let wire = checked.export(b)?;
    let proof: Value = serde_json::from_str(&wire)?;
    let images = proof["witness"]["power_images"]
        .as_array()
        .ok_or("missing power image evidence")?;
    let i = images
        .iter()
        .position(|w| w["image"] == json!(["8", "-9", "1"]))
        .ok_or("missing projection of (t-1)(t-2)")?;
    assert_eq!(images[i]["source"], json!(["2", "-3", "1"]));
    assert_eq!(images[i]["index"], 3);
    let query = || Query::solve(&checked.statement().left);
    assert_eq!(s.verify_certificate(query(), &wire, b)?, checked);
    for (field, value) in [
        ("image", json!(["4", "-5", "1"])),
        ("image", json!(["1", "-2", "1"])),
        ("source", json!(["1", "-2", "1"])),
        ("index", json!(0)),
        ("index", json!(2)),
        ("index", json!(u32::MAX)),
        ("separators", json!([])),
        ("separators", json!(["1"])),
        ("separators", json!(["2"])),
        ("separators", json!(["-3/2"])),
        ("separators", json!(["3"])),
        ("separators", json!(["3/2", "3/2"])),
    ] {
        let mut bad = proof.clone();
        bad["witness"]["power_images"][i][field] = value;
        assert!(
            s.verify_certificate(query(), &bad.to_string(), &mut s.budget())
                .is_err(),
            "{bad}"
        );
    }
    let mut other = proof.clone();
    other["witness"]["power_images"][i]["separators"] = json!(["4/3"]);
    assert!(
        s.verify_certificate(query(), &other.to_string(), &mut s.budget())
            .is_ok()
    );
    other["witness"]["power_images"] = json!([]);
    assert!(
        s.verify_certificate(query(), &other.to_string(), &mut s.budget())
            .is_err()
    );
    Ok(())
}

#[test]
fn three_crossings_cannot_be_passed_off_as_one() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    // For t = fourth root of x, the left side is (t-1)(t-2)(t-3).
    let c = s.solve(r"x^{3/4}-6x^{1/2}+11x^{1/4}-6=0", b)?;
    assert_eq!(c.conclusion().solutions.as_deref(), Some(r"\{1,16,81\}"));
    let mut bad: Value = serde_json::from_str(&c.export(b)?)?;
    let images = bad["witness"]["power_images"]
        .as_array_mut()
        .ok_or("missing projections")?;
    let triple = images
        .iter_mut()
        .find(|p| p["source"] == json!(["-6", "11", "-6", "1"]))
        .ok_or("missing cubic")?;
    assert_eq!(triple["separators"].as_array().map(Vec::len), Some(2));
    // The signs at zero and infinity still differ. The Sturm count is essential.
    triple["separators"] = json!([]);
    assert!(
        s.verify_certificate(Query::solve(&c.statement().left), &bad.to_string(), b)
            .is_err()
    );
    Ok(())
}

#[test]
fn even_power_images_can_include_false_zeros_and_shared_roots() -> Result {
    let s = Session::default();
    for (expr, answer) in [
        (r"x^{1/2}-x^{1/4}-2=0", r"\{16\}"),
        (r"x^{1/2}-x^{1/4}-2<0", r"[0,16)"),
        (r"(x^{1/4}-1)^2(x^{1/4}+1)=0", r"\{1\}"),
        (r"(x^{1/3}-2)^2(x^{1/3}+1)=0", r"\{-1,8\}"),
    ] {
        let b = &mut s.budget();
        let c = s.solve(expr, b)?;
        assert_eq!(c.conclusion().solutions.as_deref(), Some(answer), "{expr}");
        assert_eq!(
            s.verify_certificate(Query::solve(expr), &c.export(b)?, b)?,
            c
        );
    }
    Ok(())
}

#[test]
fn a_rational_separator_may_itself_be_a_cell_sample() -> Result {
    let base = Session::default();
    let b = &mut base.budget();
    let s = base.assuming("8x=27", b)?;
    let checked = s.solve("x^{2/3}-3x^{1/3}+2<0", b)?;
    assert_eq!(
        checked.conclusion().solutions.as_deref(),
        Some(r"\{\frac{27}{8}\}")
    );
    let mut proof: Value = serde_json::from_str(&checked.export(b)?)?;
    let images = proof["witness"]["power_images"]
        .as_array_mut()
        .ok_or("missing evidence")?;
    let p = images
        .iter_mut()
        .find(|r| r["index"] == 3 && r["image"] == json!(["8", "-9", "1"]))
        .ok_or("missing projection")?;
    p["separators"] = json!(["3/2"]);
    s.verify_certificate(
        Query::solve(&checked.statement().left),
        &proof.to_string(),
        b,
    )?;
    Ok(())
}
