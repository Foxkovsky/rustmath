#![allow(clippy::unwrap_used)]

use math_ffi::ffi_solve_json;
use serde_json::{Value, json};

fn solve(input: Value) -> Value {
    serde_json::from_str(&ffi_solve_json(&input.to_string())).unwrap()
}

#[test]
fn structural_input_preserves_denominator_and_returns_problem_tree() {
    let ast = json!({"version":1,"root":{"call":{"name":"frac","args":[
        {"number":"1"},{"row":[{"symbol":"x"},{"sign":"+"},{"number":"1"}]}
    ]}}});
    let response = solve(json!({"editor_ast":ast}));
    assert_eq!(response["ok"], true, "{response}");
    let expected = solve(json!({"protocol_input":"{frac({1},{x+1})}"}));
    assert!(response["problem_display"].is_object());
    assert_eq!(response["input_kind"], "FRACTION");
    for field in ["problem_display", "domain", "answer"] {
        assert_eq!(response[field], expected[field], "{field}");
    }
}

#[test]
fn original_decimals_explain_their_exact_fractions_without_replacing_product_lines() {
    let response = solve(json!({"protocol_input":"{2.5*4-1.2/0.4}"}));
    assert_eq!(response["answer"], "7");
    let lines = &response["steps"][0]["detail"]["lines"];
    for (i, (literal, numerator, denominator)) in
        [("2.5", "5", "2"), ("1.2", "6", "5"), ("0.4", "2", "5")]
            .iter()
            .enumerate()
    {
        assert_eq!(lines[i]["lhs"]["node"]["text"], *literal);
        let fraction = &lines[i]["chain"].as_array().unwrap().last().unwrap()["node"];
        assert_eq!(fraction["num"]["node"]["text"], *numerator);
        assert_eq!(fraction["den"]["node"]["text"], *denominator);
    }
    assert_eq!(lines.as_array().unwrap().len(), 5);
    assert_eq!(lines[0]["chain"][0]["node"]["num"]["node"]["text"], "25");
    assert_eq!(lines[0]["chain"][0]["node"]["den"]["node"]["text"], "10");
    assert_eq!(lines[3]["chain"][1]["node"]["num"]["node"]["text"], "20");
}

#[test]
fn structural_input_explains_each_decimal_once_and_skips_preview() {
    let ast =
        json!({"version":1,"root":{"row":[{"number":"0.25"},{"sign":"+"},{"number":"0.25"}]}});
    let repeated = solve(json!({"editor_ast":ast}));
    assert_eq!(repeated["answer"], "1/2");
    let conversions = &repeated["steps"][0]["detail"]["lines"];
    assert_eq!(conversions[0]["lhs"]["node"]["text"], "0.25");
    assert_eq!(
        conversions[0]["chain"][0]["node"]["num"]["node"]["text"],
        "25"
    );
    assert_eq!(conversions.as_array().unwrap().len(), 1);
    assert!(solve(json!({"editor_ast":ast,"preview_only":true}))["steps"][0].is_null());
}

#[test]
fn decimal_place_values_survive_leading_and_trailing_zeroes() {
    let response = solve(json!({"protocol_input":"{0.00050+0.3}"}));
    let lines = &response["steps"][0]["detail"]["lines"];
    let first = &lines[0]["chain"][0]["node"];
    assert_eq!(first["num"]["node"]["text"], "50");
    assert_eq!(first["den"]["node"]["text"], "100000");
    assert_eq!(lines[0]["chain"][1]["node"]["den"]["node"]["text"], "2000");
    assert_eq!(lines[1]["chain"].as_array().unwrap().len(), 1);
}

#[test]
fn invalid_or_conflicting_trees_never_fall_back_to_text() {
    for ast in [
        json!({"version":2,"root":{"number":"1"}}),
        json!({"version":1,"root":{"symbol":"x+1"}}),
        json!({"version":1,"root":{"row":[]}}),
        json!({"version":1,"root":{"call":{"name":"frac","args":[{"number":"1"}]}}}),
        json!({"version":1,"root":{"call":{"name":"frac","args":[{"number":"1"},{"number":"2"},{"number":"3"}]}}}),
    ] {
        assert_eq!(solve(json!({"editor_ast":ast}))["ok"], false);
        assert_eq!(
            solve(json!({"editor_ast":ast,"protocol_input":"{1+1}"}))["ok"],
            false
        );
    }
}
