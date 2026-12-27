#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

//! CLI integration coverage for M2 answers, `--vars` and `--method`.

use std::process::{Command, Output};

use serde_json::Value;

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_math-core"))
        .args(args)
        .output()
        .expect("math-core binary must run")
}

fn stdout(output: &Output) -> String {
    String::from_utf8(output.stdout.clone()).expect("stdout must be UTF-8")
}

fn exit_code(output: &Output) -> i32 {
    output.status.code().unwrap_or(-1)
}

fn payload(output: &Output) -> Value {
    serde_json::from_str(&stdout(output)).expect("stdout must be JSON")
}

fn solve_json(input: &str) -> Value {
    payload(&run(&["solve", input, "--json"]))
}

fn solve_json_var(input: &str, var: &str) -> Value {
    payload(&run(&["solve", input, "--var", var, "--json"]))
}

fn solve_json_vars(input: &str, vars: &str) -> Value {
    payload(&run(&["solve", input, "--vars", vars, "--json"]))
}

fn solve_text(input: &str) -> String {
    stdout(&run(&["solve", input]))
}

fn assert_interval_set(value: &Value, var: &str, count: usize) {
    assert_eq!(value["answer"]["kind"], "interval_set");
    assert_eq!(value["answer"]["var"], var);
    assert_eq!(
        value["answer"]["intervals"].as_array().map(Vec::len),
        Some(count)
    );
}

#[test]
fn linear_inequality_text_renders_interval_set() {
    let text = solve_text("{2x+1<5}");
    assert!(text.contains("method: inequality_linear"));
    assert!(text.contains("answer: x ∈ (-inf, 2)"), "{text}");
    assert!(text.contains("verified: true"));
}

#[test]
fn linear_inequality_json_renders_interval_set() {
    let value = solve_json("{2x+1<5}");
    assert_eq!(value["method"], "inequality_linear");
    assert_interval_set(&value, "x", 1);
    assert_eq!(value["answer"]["intervals"][0]["display"], "(-inf, 2)");
}

#[test]
fn not_equal_inequality_has_two_intervals() {
    let value = solve_json("{x!=3}");
    assert_interval_set(&value, "x", 2);
    assert_eq!(value["answer"]["intervals"][1]["display"], "(3, +inf)");
}

#[test]
fn quadratic_inequality_json_renders_single_interval() {
    let value = solve_json("{x^2-5x+6<0}");
    assert_eq!(value["method"], "inequality_sign_chart");
    assert_interval_set(&value, "x", 1);
    assert_eq!(value["answer"]["intervals"][0]["display"], "(2, 3)");
}

#[test]
fn quadratic_inequality_json_renders_union() {
    let value = solve_json("{x^2-5x+6>0}");
    assert_interval_set(&value, "x", 2);
    assert_eq!(value["answer"]["intervals"][0]["display"], "(-inf, 2)");
    assert_eq!(value["answer"]["intervals"][1]["display"], "(3, +inf)");
}

#[test]
fn all_real_inequality_renders_full_interval() {
    let value = solve_json("{x^2-2x+1>=0}");
    assert_interval_set(&value, "x", 1);
    assert_eq!(value["answer"]["intervals"][0]["display"], "(-inf, +inf)");
}

#[test]
fn empty_inequality_renders_no_solution() {
    let value = solve_json("{x^2+1<0}");
    assert_eq!(value["answer"]["kind"], "no_solution");
    assert_eq!(value["answer"]["base_set"], "real");
}

#[test]
fn parametric_equation_json_has_six_branches() {
    let value = solve_json_var("{a*x^2+b*x+c=0}", "x");
    assert_eq!(value["method"], "parametric_standard");
    assert_eq!(value["answer"]["kind"], "conditional");
    assert_eq!(
        value["answer"]["branches"].as_array().map(Vec::len),
        Some(6)
    );
}

#[test]
fn parametric_equation_text_lists_branch_conditions() {
    let text = stdout(&run(&["solve", "{a*x^2+b*x+c=0}", "--var", "x"]));
    assert!(text.contains("a = 0 and b = 0 and c = 0"), "{text}");
    assert!(text.contains("a = 0 and b != 0"), "{text}");
    assert!(text.contains("if "), "{text}");
}

#[test]
fn parametric_equation_method_flag_is_accepted() {
    let value = payload(&run(&[
        "solve",
        "{a*x^2+b*x+c=0}",
        "--var",
        "x",
        "--method",
        "parametric_standard",
        "--json",
    ]));
    assert_eq!(value["method"], "parametric_standard");
    assert_eq!(value["verified"], true);
}

#[test]
fn parametric_inequality_json_has_three_branches() {
    let value = solve_json_var("{x^2>a}", "x");
    assert_eq!(value["method"], "inequality_parametric");
    assert_eq!(value["answer"]["kind"], "conditional");
    assert_eq!(
        value["answer"]["branches"].as_array().map(Vec::len),
        Some(3)
    );
}

#[test]
fn parametric_inequality_text_lists_sign_cases() {
    let text = stdout(&run(&["solve", "{x^2>a}", "--var", "x"]));
    assert!(text.contains("a < 0"), "{text}");
    assert!(text.contains("a = 0"), "{text}");
    assert!(text.contains("a > 0"), "{text}");
    assert!(text.contains("x ∈ (-inf, +inf)"), "{text}");
}

#[test]
fn parametric_linear_inequality_has_four_branches() {
    let value = solve_json_var("{a*x>b}", "x");
    assert_eq!(
        value["answer"]["branches"].as_array().map(Vec::len),
        Some(4)
    );
}

#[test]
fn system_2x2_json_renders_assignments() {
    let value = solve_json("{system({=({x+y},{3})},{=({x-y},{1})})}");
    assert_eq!(value["method"], "system_gaussian");
    assert_eq!(value["answer"]["kind"], "system_solution");
    assert_eq!(
        value["answer"]["assignments"].as_array().map(Vec::len),
        Some(2)
    );
    assert_eq!(
        value["answer"]["free_vars"].as_array().map(Vec::len),
        Some(0)
    );
}

#[test]
fn system_2x2_text_renders_assignments() {
    let text = solve_text("{system({=({x+y},{3})},{=({x-y},{1})})}");
    assert!(text.contains("answer: x = 2, y = 1"), "{text}");
    assert!(text.contains("method: system_gaussian"));
}

#[test]
fn system_2x2_has_four_alternatives() {
    let value = solve_json("{system({=({x+y},{3})},{=({x-y},{1})})}");
    assert_eq!(value["alternatives"].as_array().map(Vec::len), Some(4));
    assert_eq!(value["alternatives"][0]["method"], "system_substitution");
}

#[test]
fn system_3x3_json_renders_assignments() {
    let value = solve_json("{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}");
    assert_eq!(value["answer"]["kind"], "system_solution");
    assert_eq!(
        value["answer"]["assignments"].as_array().map(Vec::len),
        Some(3)
    );
    assert_eq!(value["alternatives"].as_array().map(Vec::len), Some(4));
}

#[test]
fn system_3x3_text_renders_assignments() {
    let text = solve_text("{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}");
    assert!(text.contains("answer: x = 2, y = 2, z = 2"), "{text}");
}

#[test]
fn system_degenerate_renders_free_variable() {
    let value = solve_json("{system({=({x+y},{2})},{=({2x+2y},{4})})}");
    assert_eq!(value["answer"]["kind"], "system_solution");
    assert_eq!(value["answer"]["free_vars"][0], "y");
    assert!(solve_text("{system({=({x+y},{2})},{=({2x+2y},{4})})}").contains("(free: y)"));
}

#[test]
fn inconsistent_system_renders_no_solution() {
    let value = solve_json("{system({=({x+y},{1})},{=({x+y},{2})})}");
    assert_eq!(value["answer"]["kind"], "no_solution");
}

#[test]
fn vars_flag_enables_parametric_system() {
    let value = solve_json_vars("{system({=({a*x+y},{1})},{=({x+a*y},{1})})}", "x,y");
    assert_eq!(value["method"], "system_parametric");
    assert_eq!(value["answer"]["kind"], "conditional");
    assert_eq!(
        value["answer"]["branches"].as_array().map(Vec::len),
        Some(3)
    );
}

#[test]
fn vars_flag_accepts_spaces_between_names() {
    let value = solve_json_vars("{system({=({a*x+y},{1})},{=({x+a*y},{1})})}", "x, y");
    assert_eq!(value["method"], "system_parametric");
    assert_eq!(value["verified"], true);
}

#[test]
fn vars_flag_rejects_empty_list() {
    let output = run(&["solve", "{2+3}", "--vars", ",", "--json"]);
    assert_eq!(exit_code(&output), 1);
    assert_eq!(payload(&output)["error"]["kind"], "usage_error");
}

#[test]
fn parametric_system_text_lists_branch_conditions() {
    let text = stdout(&run(&[
        "solve",
        "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}",
        "--vars",
        "x,y",
    ]));
    assert!(text.contains("a - 1 = 0"), "{text}");
    assert!(text.contains("a + 1 = 0"), "{text}");
    assert!(text.contains("free: y"), "{text}");
}

#[test]
fn verify_conditional_reports_every_branch() {
    let value = payload(&run(&["verify", "{x^2>a}", "--var", "x"]));
    assert_eq!(value["verified"], true);
    assert_eq!(value["branch_reports"].as_array().map(Vec::len), Some(3));
    assert!(
        value["branch_reports"]
            .as_array()
            .unwrap()
            .iter()
            .all(|branch| !branch["step_reports"].as_array().unwrap().is_empty())
    );
}

#[test]
fn solve_conditional_also_includes_branch_reports() {
    let value = solve_json_var("{a*x+y=1}", "x");
    assert_eq!(value["answer"]["kind"], "conditional");
    assert!(
        value["branch_reports"]
            .as_array()
            .is_some_and(|items| !items.is_empty())
    );
}

#[test]
fn m2_obligations_render_named_kinds() {
    let inequality = solve_json("{x^2-5x+6<0}");
    let inequality_steps = inequality["steps"].as_array().unwrap();
    assert_eq!(
        inequality_steps.last().unwrap()["obligation"]["kind"],
        "interval_sign_proof"
    );
    let system = solve_json("{system({=({x+y},{3})},{=({x-y},{1})})}");
    let steps = system["steps"].as_array().unwrap();
    assert!(
        steps
            .iter()
            .any(|step| step["obligation"]["kind"] == "matrix_step")
    );
    assert!(
        steps
            .iter()
            .any(|step| step["obligation"]["kind"] == "system_substitution")
    );
    let parametric = solve_json_var("{a*x^2+b*x+c=0}", "x");
    let param_steps = parametric["steps"].as_array().unwrap();
    assert_eq!(param_steps[0]["rule"], "param_quad_discriminant");
    assert_eq!(
        param_steps.last().unwrap()["obligation"]["kind"],
        "parametric_case_split"
    );
}

#[test]
fn method_flag_accepts_m2_method_names() {
    let value = payload(&run(&[
        "solve",
        "{x^2-5x+6<0}",
        "--method",
        "inequality_sign_chart",
        "--json",
    ]));
    assert_eq!(value["method"], "inequality_sign_chart");
    assert_eq!(value["verified"], true);
}

#[test]
fn help_mentions_vars_and_methods() {
    let text = stdout(&run(&["--help"]));
    assert!(text.contains("--vars x,y"), "{text}");
    assert!(text.contains("all 69 built-in method ids"), "{text}");
}

#[test]
fn nonlinear_pairs_are_visible_in_text_and_report_completeness_in_json() {
    let q = "{system({=({x+y},{3})},{=({x*y},{2})})}";
    let text = solve_text(q);
    assert!(
        text.contains("(x, y) ∈ {(1, 2), (2, 1)} (completeness: complete)"),
        "{text}"
    );
    let payload = solve_json(q);
    assert_eq!(payload["answer"]["kind"], "solution_tuples");
    assert_eq!(payload["answer"]["completeness"], "complete");
    assert_eq!(payload["answer"]["vars"], serde_json::json!(["x", "y"]));
    assert_eq!(payload["answer"]["tuples"][1][0]["value"]["int"], "2");
}

#[test]
fn conditional_systems_include_the_solutions_of_each_branch_in_text() {
    let text = solve_text("{system({=({x^2+y^2},{1})},{=({x+y},{a})})}");
    assert!(text.contains("(x, y) ∈"), "{text}");
    assert!(!text.contains("unknown"), "{text}");
}

#[test]
fn a_free_reciprocal_answer_includes_the_missing_values_in_plain_text() {
    for rhs in ["a", "b"] {
        let input = format!(
            "{{system({{frac({{1}},{{x}})+frac({{1}},{{y}})=1}},{{frac({{a}},{{x}})+frac({{a}},{{y}})={rhs}}})}}"
        );
        let text = stdout(&run(&["solve", &input]));
        let answer = text
            .lines()
            .find(|line| line.starts_with("answer: "))
            .expect("solution line");
        assert!(
            answer.contains("y != 0") && answer.contains("y != 1"),
            "{answer}"
        );
        assert!(!answer.contains("otherwise:"), "{answer}");
    }
}
