//! Regression tests for 2D/3D iterated integrals including polynomial regions,
//! inside-out elementary FTC, and polar/cylindrical/spherical coordinate transforms.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, Opts, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

const CASES: &[(&str, &str)] = &[
    (
        "sch_44_2",
        "{integral_def({0},{1},{integral_def({x^3},{x},{x^2+y^2},{y})},{x})}",
    ),
    (
        "sch_44_4",
        r"{integral_def({0},{frac({\pi},{2})},{integral_def({0},{cos({t})},{r^2*sin({t})},{r})},{t})}",
    ),
    (
        "sch_44_7",
        "{integral_def({1},{2},{integral_def({0},{y},{x*root2({y^2-x^2})},{x})},{y})}",
    ),
    (
        "sch_44_9",
        r"{integral_def({0},{frac({\pi},{2})},{integral_def({0},{cos({y})},{\e^x*sin({y})},{x})},{y})}",
    ),
    (
        "sch_44_10",
        "{integral_def({0},{1},{integral_def({x^2},{x},{root2({frac({y},{x})})},{y})},{x})}",
    ),
    (
        "sch_44_11",
        "{integral_def({0},{1},{integral_def({x^2},{x},{x},{y})},{x})}",
    ),
    (
        "sch_44_13",
        "{integral_def({0},{root2({3})},{integral_def({frac({y^2},{3})},{4-y^2},{x-y},{x})},{y})}",
    ),
    (
        "sch_44_15",
        "{integral_def({0},{1},{integral_def({y^2},{y},{frac({sin({y})},{y})},{x})},{y})}",
    ),
    (
        "sch_44_27",
        r"{integral_def({0},{frac({\pi},{2})},{integral_def({0},{cos({x})},{x^2},{y})},{x})}",
    ),
    (
        "sch_44_28",
        r"{integral_def({0},{3},{integral_def({0},{x^2},{\e^(x^3)},{y})},{x})}",
    ),
    (
        "sch_44_33",
        r"{integral_def({0},{frac({\pi},{2})},{integral_def({1},{1+cos({t})},{r*sin({t})},{r})},{t})}",
    ),
    (
        "sch_44_35_polar_disk",
        "{integral_def({0},{1},{integral_def({0},{root2({1-x^2})},{(x^2+y^2)^(frac({5},{2}))},{y})},{x})}",
    ),
    (
        "sch_44_39_polar_sector",
        "{integral_def({0},{frac({3},{2})},{integral_def({root2({3})*x},{root2({9-x^2})},{2*x*y},{y})},{x})}",
    ),
    (
        "sch_44_44_polar_offset",
        "{integral_def({0},{2},{integral_def({0},{root2({2*x-x^2})},{x},{y})},{x})}",
    ),
    (
        "sch_44_64_3d_poly",
        "{integral_def({0},{2},{integral_def({0},{4-2*y},{integral_def({0},{4-x-2*y},{x},{z})},{x})},{y})}",
    ),
    (
        "sch_44_65_3d_sph_direct",
        r"{integral_def({0},{2*\pi},{integral_def({0},{\pi},{integral_def({0},{a},{r^4*sin({p})},{r})},{p})},{t})}",
    ),
    (
        "d4_9_122_cyl",
        "{integral_def({-a},{a},{integral_def({-root2({a^2-x^2})},{root2({a^2-x^2})},{integral_def({frac({h*(x^2+y^2)},{a^2})},{h},{root2({x^2+y^2})},{z})},{y})},{x})}",
    ),
    (
        "d4_9_123_cyl",
        "{integral_def({-2},{2},{integral_def({-root2({4-x^2})},{root2({4-x^2})},{integral_def({frac({x^2+y^2},{2})},{2},{x^2+y^2},{z})},{y})},{x})}",
    ),
    (
        "d4_9_127_sph_cone",
        "{integral_def({0},{frac({R},{root2({2})})},{integral_def({0},{root2({frac({R^2},{2})-x^2})},{integral_def({root2({x^2+y^2})},{root2({R^2-x^2-y^2})},{1},{z})},{y})},{x})}",
    ),
    (
        "d4_9_128_sph_octant",
        "{integral_def({0},{a},{integral_def({0},{root2({a^2-x^2})},{integral_def({0},{root2({a^2-x^2-y^2})},{z},{z})},{y})},{x})}",
    ),
];

#[test]
fn iterated_2d_3d_and_coordinate_transforms_prove() {
    let mut fails = Vec::new();
    for &(id, proto) in CASES {
        let expr = parse_p(proto);
        match solve(&expr, &Opts::new()) {
            Ok(mut sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    fails.push(format!("{id}: VERIFY failed {rep:?}"));
                } else if sol.confidence != Confidence::Proved {
                    fails.push(format!("{id}: expected Proved, got {:?}", sol.confidence));
                } else if let Answer::Expr(val) = &sol.answer {
                    let wrong = Expr::add(vec![val.clone(), Expr::int(1)]);
                    if let Some(last) = sol.steps.last_mut() {
                        last.after = wrong.clone();
                    }
                    sol.answer = Answer::Expr(wrong);
                    if verify(&sol).passed() {
                        fails.push(format!("{id}: forged answer accepted!"));
                    }
                }
            }
            Err(e) => fails.push(format!("{id}: SOLVE failed {e:?}")),
        }
    }
    assert!(
        fails.is_empty(),
        "Iterated failures ({}):\n{}",
        fails.len(),
        fails.join("\n")
    );
}
