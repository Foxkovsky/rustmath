//! Regression gate ensuring all 29 former textbook verification failures either
//! solve cleanly with a verified proof or return a clean non-VF error.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Expr, Opts, SymbolId, Unsupported, to_expr};
use math_core::engine::solve;
use math_core::parser::parse_protocol;
use math_core::verify;

fn parse_p(proto: &str) -> Expr {
    let node =
        parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed for `{proto}`: {e:?}"));
    to_expr(&node).unwrap_or_else(|e| panic!("convert failed for `{proto}`: {e:?}"))
}

const CASES: &[(&str, Option<&str>, &str)] = &[
    (
        "d4_10_53",
        None,
        "{x*derivation_prime({y})-y cos({ln({frac({y},{x})})})=0}",
    ),
    ("gal_11_72_v", Some("x"), "{(x^2-3)^(-0.91)}"),
    (
        "gal_11_85_a",
        None,
        "{9 ((2 root({3},{54}))^(frac({1},{3}))-(3 root2({0.375}))^(frac({1},{3})))^(-4)}",
    ),
    (
        "gal_4_81_d",
        None,
        "{root2({frac({root2({3})+root2({2})+1},{2})*frac({root2({3})+root2({2})-1},{2})*frac({root2({3})-root2({2})+1},{2})*frac({1+root2({2})-root2({3})},{2})})}",
    ),
    ("gal_5_108", Some("x"), "{(a+2) x^2+2(a+2) x+2=0}"),
    (
        "gal_5_109",
        Some("x"),
        "{(a^2-6a+8) x^2+(a^2-4) x+(10-3a-a^2)=0}",
    ),
    ("gal_5_34_g", Some("x"), "{a b x^2+(a^2-b^2) x+(a-b)^2=0}"),
    ("gal_5_34_v", Some("x"), "{a b x^2+(a^2+b^2) x+a b=0}"),
    ("gal_8_111_g", Some("a"), "{a x^2-4a x-3<=0}"),
    ("gal_8_111_v", Some("a"), "{a x^2+4x+a+3<0}"),
    ("gal_8_112_b", Some("b"), "{b x^2+4b x+5<=0}"),
    ("gal_8_112_v", Some("b"), "{b x^2+(2b+3) x+b-1>=0}"),
    (
        "gal_9_128_b",
        None,
        "{system({=({x abs({y})},{-1})},{=({x^2+y^2},{2})})}",
    ),
    (
        "gal_9_169_b",
        None,
        "{system({=({x^2-5x y+4y^2},{0})},{=({y abs({y})-x abs({x})},{15})})}",
    ),
    (
        "gal_9_169_g",
        None,
        "{system({=({x^2-2x y-3y^2},{0})},{=({x abs({x})-y abs({y})},{2})})}",
    ),
    (
        "gal_9_170_a",
        None,
        "{system({=({x^2-2 abs({x}) y+y^2},{4})},{=({x^2-3 abs({x}) y-y^2},{3})})}",
    ),
    (
        "gal_9_170_b",
        None,
        "{system({=({x^2-2x abs({y})},{3})},{=({y^2+3x abs({y})},{-2})})}",
    ),
    (
        "gal_9_86_b",
        None,
        "{system({=({abs({y})},{(x-2)^3})},{=({x^2+y^2},{6x-8})})}",
    ),
    (
        "sk_1_095",
        None,
        "{frac({(a^2-b^2)(a^2+a root({3},{b})+root({3},{b^2}))},{a^3 root({3},{b})+a root2({a-b^2}) root({3},{b})-root2({a b^2})})/frac({a^3-b},{a^3 root({3},{b})-6 root2({a^3 b^2})-root({3},{b^2})+a root2({a})})}",
    ),
    (
        "sk_1_111",
        None,
        "{(-4a^3 root({3},{frac({root2({a x})},{a^2})}))^3+(-10a root2({x})*root2({(a x^(-1))^2}))+(-2 (root({3},{a^4}) root2({frac({x},{a})}))^2)^3}",
    ),
    (
        "sk_1_120",
        None,
        "{frac({root({4},{7 root({3},{54})+15 root({3},{128})})},{root({3},{4 root({4},{32})})+root({3},{9 root({4},{162})})})}",
    ),
    (
        "sk_1_210",
        None,
        "{root2({frac({p^2-q root2({p})},{root2({p})-root({3},{q})})+p root({3},{q})})*(p+6 root2({p^3 q^2}))^(-frac({1},{2}))}",
    ),
    (
        "sk_1_272",
        None,
        "{((z-3) (z+3)^(-1)-frac({(z+3)^(frac({3},{2}))},{root2({(z^2-9)(z-3)})}))^(frac({1},{3})-frac({z},{18})-frac({1},{2z}))*(z+3)^(-1)}",
    ),
    (
        "sk_2_087",
        None,
        "{system({=({x+y+frac({x},{y})},{9})},{=({frac({(x+y) x},{y})},{20})})}",
    ),
    (
        "sk_4_307",
        None,
        "{2 (sin({2α}))^2+root2({3}) sin({4α})-frac({4 tan({2α*(1-(tan({2α}))^2)})},{sin({8α*(1+(tan({2α}))^2)^2})})}",
    ),
    (
        "sk_7_137",
        None,
        "{frac({1},{3}) log({271+3^(2 root2({2}))},{10})+log({10},{10})=2}",
    ),
    (
        "sk_7_315",
        None,
        "{frac({(log({b},{10})*2^(log({log({b},{10})},{2})))^(frac({1},{2}))*(log({b^2},{10}))^(-frac({1},{2}))},{root2({frac({(log({b},{10}))^2+1},{2 log({b},{10})})+1-10^(0.5 log({log({b^(frac({1},{2}))},{10})},{10}))})})}",
    ),
    (
        "sk_8_119",
        Some("x"),
        "{frac({m^2 x+1},{2})-frac({m^2 x+3},{3})<frac({m+9x},{6})}",
    ),
];

#[test]
fn all_baseline_vfs_eliminated() {
    let mut failures = Vec::new();
    for &(id, target, proto) in CASES {
        let expr = parse_p(proto);
        let opts = match target {
            Some(t) => Opts::new().with_target_var(SymbolId::new(t)),
            None => Opts::new(),
        };
        match solve(&expr, &opts) {
            Ok(sol) => {
                let rep = verify(&sol);
                if !rep.passed() {
                    failures.push(format!("{id}: verify failed {rep:?}"));
                }
            }
            Err(Unsupported::VerificationFailed { rule, failure }) => {
                failures.push(format!(
                    "{id}: VF rule={} failure={failure:?}",
                    rule.as_str()
                ));
            }
            Err(_) => {}
        }
    }
    assert!(
        failures.is_empty(),
        "Remaining baseline VFs ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
