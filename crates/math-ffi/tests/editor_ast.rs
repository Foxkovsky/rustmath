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
