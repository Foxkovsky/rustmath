//! Exact replay of affine relations between exponents.
use rustmath::{Query, Session};
use serde_json::{Value, json};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

fn replay_cases(cases: &[(&str, &str, &str)]) -> Result {
    let s = Session::default();
    for &(input, domain, answer) in cases {
        let b = &mut s.budget();
        let c = s
            .solve(input, b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        assert_eq!(c.conclusion().domain, domain, "{input}");
        assert_eq!(c.conclusion().solutions.as_deref(), Some(answer), "{input}");
        assert_eq!(
            s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?,
            c
        );
    }
    Ok(())
}

#[test]
fn proportional_radicals_allow_shifts_holes_and_singletons() -> Result {
    replay_cases(&[
        (
            r"\frac{3^{\sqrt{-12x}}+3}{4}=3^{\sqrt{-3x}}",
            r"(-\infty,0]",
            r"\{-\frac{1}{3},0\}",
        ),
        (
            r"4\cdot3^{\sqrt{x+2}}=3^{\sqrt{4x+8}}+3",
            r"[-2,\infty)",
            r"\{-2,-1\}",
        ),
        (
            r"3^{\sqrt{4x}+1}+9=12\cdot3^{\sqrt{x}}",
            r"[0,\infty)",
            r"\{0,1\}",
        ),
        (
            r"3^{\frac{(x-1)\sqrt{4x}}{x-1}}+3=4\cdot3^{\sqrt{x}}",
            r"[0,1) \cup (1,\infty)",
            r"\{0\}",
        ),
        (
            r"3^{\sqrt{-4x^2}}+3=4\cdot3^{\sqrt{-x^2}}",
            r"\{0\}",
            r"\{0\}",
        ),
    ])
}

#[test]
fn proportional_exponents_can_vanish_and_have_poles() -> Result {
    replay_cases(&[
        (r"16^{\sqrt{x}}=3^{\sqrt{x}}", r"[0,\infty)", r"\{0\}"),
        (
            r"\frac{2^{4\sqrt{x}}}{3^{5\sqrt{x}}}=\frac{16}{243}",
            r"[0,\infty)",
            r"\{1\}",
        ),
        (
            r"2^{4/\sqrt{x}}/3^{1/\sqrt{x}}=\frac{16}{3}",
            r"(0,\infty)",
            r"\{1\}",
        ),
        (
            r"5^{4(\sqrt{x}-1)}=7^{3(\sqrt{x}-1)}",
            r"[0,\infty)",
            r"\{1\}",
        ),
        (r"2^{4\log_5(x)}3^{3\log_5(x)}=432", r"(0,\infty)", r"\{5\}"),
        (
            r"\frac{2^{4/(x-2)}}{3^{3/(x-2)}}=\frac{16}{27}",
            r"(-\infty,2) \cup (2,\infty)",
            r"\{3\}",
        ),
        (r"3^{3^x}+(\frac{1}{3})^{3^x-1}=4", r"\mathbb{R}", r"\{0\}"),
        (
            r"(16^{\sqrt{x}}-3^{\sqrt{x}})/(16^{\sqrt{x}}-3^{\sqrt{x}})=1",
            r"(0,\infty)",
            r"(0,\infty)",
        ),
    ])
}

#[test]
fn exponent_scale_must_satisfy_the_original_identity() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"16^{\sqrt{x}}3^{\sqrt{x}}=48", b)?;
    let mut wire: Value = serde_json::from_str(&c.export(b)?)?;
    assert_eq!(wire["witness"]["scales"], json!(["1/4"]));
    for scales in [
        json!([]),
        json!(["1/3"]),
        json!(["-1/4"]),
        json!(["1/4", "1/4"]),
        json!(["0", "1/4"]),
        json!(["1/4", "17"]),
        json!(["1/17", "1/4"]),
        json!(["1", "1/4"]),
        json!(["2/8"]),
    ] {
        wire["witness"]["scales"] = scales;
        let got = s.verify_certificate(
            Query::solve(&c.statement().left),
            &wire.to_string(),
            &mut s.budget(),
        );
        assert!(got.is_err(), "{wire}");
    }
    Ok(())
}

#[test]
fn shifted_exponents_keep_both_original_holes() -> Result {
    let s = Session::default();
    let domain = r"(-\infty,1) \cup (1,2) \cup (2,\infty)";
    // The first product is (8/81)(8/9)^x where both exponents exist.
    let product = r"2^{3\frac{x^2-1}{x-1}}3^{-2\frac{x^2-4}{x-2}}";
    for (input, expected) in [
        (format!(r"{product}=\frac{{8}}{{81}}"), r"\{0\}"),
        (format!(r"{product}=\frac{{64}}{{729}}"), r"\varnothing"),
        (format!(r"{product}>\frac{{8}}{{81}}"), r"(-\infty,0)"),
        (
            r"2^{3\frac{x^2-1}{x-1}}2^{-3\frac{x^2-4}{x-2}}=\frac{1}{8}".to_owned(),
            domain,
        ),
    ] {
        let b = &mut s.budget();
        let c = s
            .solve(&input, b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        assert_eq!(c.conclusion().domain, domain, "{input}");
        assert_eq!(
            c.conclusion().solutions.as_deref(),
            Some(expected),
            "{input}"
        );
        s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?;
    }
    Ok(())
}

#[test]
fn ordered_sum_requires_its_sign_boundary_and_cannot_relabel_a_cell() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"7^x+3^x-5^x-2^x>0", b)?;
    let wire: Value = serde_json::from_str(&c.export(b)?)?;
    assert_eq!(wire["report"]["cells"][1]["left"], json!("false"));
    let mut missing = wire.clone();
    missing["witness"]["basis"] = json!(["1"]);
    missing["witness"]["points"] = json!([]);
    let mut forged = wire.clone();
    forged["report"]["cells"][1]["left"] = json!("true");
    let mut wrong_scale = wire;
    wrong_scale["witness"]["scales"] = json!(["2"]);
    for bad in [missing, forged, wrong_scale] {
        assert!(
            s.verify_certificate(
                Query::solve(&c.statement().left),
                &bad.to_string(),
                &mut s.budget()
            )
            .is_err()
        );
    }
    Ok(())
}

#[test]
fn proportional_radicals_must_agree_on_open_cells_too() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.solve(r"2^{\sqrt{12x}}=3^{\sqrt{3x}}", b)?;
    assert_eq!(c.conclusion().solutions.as_deref(), Some(r"\{0\}"));
    let mut wire: Value = serde_json::from_str(&c.export(b)?)?;
    assert!(
        wire["witness"]["scales"]
            .as_array()
            .is_some_and(|s| !s.is_empty())
    );
    for scales in [json!([]), json!(["-2", "-1/2"]), json!(["1/3", "3"])] {
        wire["witness"]["scales"] = scales;
        assert!(
            s.verify_certificate(
                Query::solve(&c.statement().left),
                &wire.to_string(),
                &mut s.budget()
            )
            .is_err()
        );
    }
    Ok(())
}
