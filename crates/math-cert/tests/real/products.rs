//! Each submitted graph must participate in an exact product identity.
use super::{CertError, Limits, Op, Result, apply, n, program, proof, section, var, witness, x};
use serde_json::{Value, json};

fn three_lines() -> Value {
    // x y² = x³. The first graph owns x≠0, y=x. The second graph has
    // x≠0, y=-x. The entire vertical line belongs to the last chart.
    let c = proof(
        &["x", "y"],
        program(vec![
            x(),
            var("y"),
            n("2"),
            n("3"),
            apply(Op::Power, &[1, 2]),
            apply(Op::Power, &[0, 3]),
            apply(Op::Multiply, &[0, 4]),
            apply(Op::Equal, &[6, 5]),
        ]),
        vec![],
        witness(&["0", "1"], &["0"]),
    );
    let mut pipe = json!(c);
    pipe["projection"]["bindings"] = json!([{"kind":"polynomial","column":1,"row":0}]);
    pipe["splits"] = json!([{
        "coefficient":{"numerator":["0","1"],"denominator":["1"]},
        "factors":[
            {"numerator":["0","1"],"denominator":["1"],"multiplicity":1},
            {"numerator":["0","-1"],"denominator":["1"],"multiplicity":1}
        ]
    }]);
    pipe["branches"] = json!([
        {"parent":0,"binding":0,"choice":{"kind":"factor","index":1},
            "witness":c.witness,"claim":c.claim},
        {"parent":0,"binding":0,"choice":{"kind":"fiber","value":"0"},
            "witness":witness(&["1"],&[]),"claim":c.claim}
    ]);
    pipe
}

fn replay(input: &Value) -> Result<section::Report> {
    let c = section::decode(&input.to_string())?;
    section::verify(&c.request, &c, Limits::default())
}

#[test]
fn the_complete_product_is_independent_of_the_original_expression_shape() -> Result {
    let r = replay(&three_lines())?;
    assert_eq!(r.charts.len(), 3);
    for (i, c) in r.charts.iter().enumerate() {
        if i == 2 {
            assert_eq!(c.domain, [true]);
            assert_eq!(c.coordinate, Some(1));
        } else {
            assert_eq!(c.domain, [true, false, true]);
            assert_eq!(c.coordinate, Some(0));
        }
    }
    Ok(())
}

#[test]
fn each_primitive_factor_content_and_child_is_mandatory() {
    for j in 0..15 {
        let mut c = three_lines();
        let split = &mut c["splits"][0];
        let f = &mut split["factors"][0];
        match j {
            0 => f["numerator"] = json!(["0", "-1"]),
            1 => f["denominator"] = json!(["0", "1"]),
            2 => f["multiplicity"] = json!(2),
            3 => f["multiplicity"] = json!(0),
            4 => f["multiplicity"] = json!(u32::MAX),
            5 => split["coefficient"]["numerator"] = json!(["1"]),
            6 => split["coefficient"]["denominator"] = json!(["0", "1"]),
            7 => split["factors"] = json!([]),
            8 => c["branches"][0]["choice"]["index"] = json!(0),
            9 => c["branches"][1]["choice"]["value"] = json!("1"),
            10 => c["branches"][0]["witness"] = json!(witness(&["1"], &[])),
            11 => c["splits"] = json!([]),
            12 => c["branches"][0]["splits"] = c["splits"].clone(),
            13 => {
                *f = json!({"numerator":["0","0","1"],"denominator":["0","1"],"multiplicity":1});
                split["coefficient"]["numerator"] = json!(["1"]);
            }
            _ => {
                split["coefficient"] = json!({"numerator":["0","0","1"],"denominator":["0","1"]});
            }
        }
        assert!(replay(&c).is_err(), "mutation {j}");
    }
}

#[test]
fn a_zero_leading_coefficient_can_leave_a_root_on_another_graph() -> Result {
    // (xy-1)(y-2)=0. The second graph keeps x=0, but its intersection
    // with the first at x=1/2 is already covered.
    let mut c = three_lines();
    c["request"]["system"]["input"] = json!(program(vec![
        x(),
        var("y"),
        n("1"),
        n("2"),
        n("0"),
        apply(Op::Multiply, &[0, 1]),
        apply(Op::Subtract, &[5, 2]),
        apply(Op::Subtract, &[1, 3]),
        apply(Op::Multiply, &[6, 7]),
        apply(Op::Equal, &[8, 4])
    ]));
    c["splits"][0] = json!({
        "coefficient":{"numerator":["1"],"denominator":["1"]},
        "factors":[
            {"numerator":["1"],"denominator":["0","1"],"multiplicity":1},
            {"numerator":["2"],"denominator":["1"],"multiplicity":1}
        ]
    });
    c["branches"]
        .as_array_mut()
        .ok_or(CertError::RouteMismatch)?
        .pop();
    c["branches"][0]["witness"] = json!(witness(&["-1/2", "1"], &["1/2"]));
    let r = replay(&c)?;
    assert_eq!(r.charts[0].domain, [true, false, true]);
    assert_eq!(r.charts[1].domain, [true, false, true]);
    assert_eq!(r.charts[0].coordinate, r.charts[1].coordinate);
    Ok(())
}

fn parabolas() -> Value {
    let c = proof(
        &["x", "y"],
        program(vec![
            x(),
            var("y"),
            n("2"),
            n("0"),
            apply(Op::Power, &[0, 2]),
            apply(Op::Power, &[1, 2]),
            apply(Op::Subtract, &[1, 4]),
            apply(Op::Subtract, &[0, 5]),
            apply(Op::Multiply, &[6, 7]),
            apply(Op::Equal, &[8, 3]),
        ]),
        vec![],
        witness(&["1"], &[]),
    );
    let mut pipe = json!(c);
    pipe["projection"]["bindings"] = json!([{"kind":"polynomial","column":1,"row":0}]);
    let square = json!({"numerator":["0","0","1"],"denominator":["1"],"multiplicity":1});
    pipe["splits"] = json!([{
        "coefficient":{"numerator":["1"],"denominator":["1"]},
        "factors":[square],"reverse":[square]
    }]);
    pipe["branches"] = json!([{
        "parent":0,"binding":0,"choice":{"kind":"reverse","index":0},
        "witness":witness(&["0","-1","0","0","1"],&["0","1"]),"claim":c.claim
    }]);
    pipe
}

#[test]
fn the_reverse_chart_is_derived_from_the_parent_and_excludes_both_intersections() -> Result {
    let proof = parabolas();
    let r = replay(&proof)?;
    assert_eq!(r.charts.len(), 2);
    assert_eq!(r.charts[0].coordinate, Some(0));
    assert_eq!(r.charts[1].coordinate, Some(1));
    assert_eq!(r.charts[0].domain, [true]);
    assert_eq!(r.charts[1].domain, [true, false, true, false, true]);
    for i in 0..14 {
        let mut bad = proof.clone();
        let split = &mut bad["splits"][0];
        let f = &mut split["reverse"][0];
        match i {
            0 => f["numerator"] = json!(["0", "1"]),
            1 => f["denominator"] = json!(["0", "1"]),
            2 => f["multiplicity"] = json!(0),
            3 => f["multiplicity"] = json!(usize::MAX),
            4 => f["numerator"] = json!(["0", "0", "1", "0"]),
            5 => f["denominator"] = json!(["2"]),
            6 => split["reverse"] = json!([]),
            7 => split["factors"] = json!([]),
            8 => bad["branches"] = json!([]),
            9 => bad["branches"][0]["choice"]["kind"] = json!("factor"),
            10 => bad["branches"][0]["choice"]["index"] = json!(1),
            11 => bad["branches"][0]["witness"] = json!(witness(&["0", "1"], &["0"])),
            12 => bad["branches"][0]["splits"] = proof["splits"].clone(),
            _ => bad["request"]["system"]["input"]["terms"][7]["args"] = json!([5, 0]),
        }
        assert!(replay(&bad).is_err(), "mutation {i}");
    }
    Ok(())
}
