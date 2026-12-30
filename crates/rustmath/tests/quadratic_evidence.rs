//! Quadratic coefficients and bases are checked against the original expression.
use rustmath::{Query, Session};
use serde_json::{Value, json};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn the_base_and_the_comparison_value_must_each_be_proved() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let answer = s.solve(r"(2+\sqrt{3})^x \ge 7+4\sqrt{3}", b)?;
    let wire: Value = serde_json::from_str(&answer.export(b)?)?;
    let request = || Query::solve(&answer.statement().left);
    let base = json!({"a":"2","b":"1","d":3,"power":[1,1]});
    let target = json!({"a":"7","b":"4","d":3});
    assert_eq!(wire["witness"]["quadratics"], json!([base, target]));
    assert_eq!(
        answer.conclusion().solutions.as_deref(),
        Some(r"[2,\infty)")
    );
    assert_eq!(
        s.verify_certificate(request(), &wire.to_string(), b)?,
        answer
    );
    for values in [
        json!([]),
        json!([base]),
        json!([target]),
        json!([target, base]),
        json!([base, base, target]),
        json!([{"a":"2","b":"-1","d":3,"power":[1,1]}, target]),
        json!([{"a":"2","b":"1","d":3,"power":[-1,1]}, target]),
        json!([{"a":"2","b":"1","d":3,"power":[2,2]}, target]),
        json!([{"a":"2","b":"1","d":3,"power":[1,0]}, target]),
        json!([{"a":"2","b":"1","d":3,"power":[i64::MIN,1]}, target]),
        json!([{"a":"2","b":"1","d":9,"power":[1,1]}, target]),
        json!([{"a":"2","b":"1","d":10001,"power":[1,1]}, target]),
        json!([{"a":"4/2","b":"1","d":3,"power":[1,1]}, target]),
        json!([base,{"a":"7","b":"-4","d":3}]),
        json!([base,{"a":"7","b":"2","d":3}]),
        json!([base,{"a":"7","b":"4","d":3,"power":[1,1]}]),
    ] {
        let mut bad = wire.clone();
        bad["witness"]["quadratics"] = values;
        let got = s.verify_certificate(request(), &bad.to_string(), &mut s.budget());
        assert!(got.is_err(), "accepted {}", bad["witness"]["quadratics"]);
    }
    Ok(())
}
