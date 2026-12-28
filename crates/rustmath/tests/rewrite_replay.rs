use rustmath::{DerivationCheck, Goal, Interpretation, Profile, Session, Status, Timing, Verdict};
use serde_json::{Value, json};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn derivative_replay_needs_both_the_original_domain_and_the_value() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    for (guard, right, expected, total) in [
        (r"x\ne0", "1", true, 2),
        (r"x\ne0", "2", false, 2),
        ("x>0", "1", false, 1),
    ] {
        let c = s.check_derivative("1/(1/x)", right, &[guard], b)?;
        let input = c.submission();
        let proof = c.export(b)?;
        let packet: Value = serde_json::from_str(&proof)?;
        assert_eq!(
            packet["leaves"].as_array().ok_or("missing leaves")?.len(),
            total
        );
        let r = s.verify_derivation_certificate(input, &proof, &mut s.budget())?;
        assert_eq!(r.accepted(), expected);
        let DerivationCheck::Rewrite(copy) = r else {
            return Err("expected rewrite".into());
        };
        assert_eq!(copy, c);
        for key in ["goal", "guards", "right"] {
            let mut edit = packet.clone();
            edit["submission"][key] = match key {
                "goal" => json!("strict"),
                "guards" => json!(["x < -1"]),
                _ => json!("7"),
            };
            assert!(
                s.verify_derivation_certificate(input, &edit.to_string(), &mut s.budget())
                    .is_err()
            );
            let request = serde_json::from_value(edit["submission"].clone())?;
            let result =
                s.verify_derivation_certificate(&request, &edit.to_string(), &mut s.budget());
            if total == 1 && key == "goal" {
                // Both operations must reject the same domain loss. Only the
                // domain leaf was required and the expected input also changed.
                let DerivationCheck::Rewrite(d) = result? else {
                    return Err("wanted domain check".into());
                };
                assert_eq!(d.goal(), Goal::Strict);
                assert_eq!(d.domain_check().status(), Status::Disproved);
                assert!(d.equality_check().is_none() && d.value().is_none());
            } else {
                assert!(result.is_err(), "{key}, {total}");
            }
        }
    }
    Ok(())
}

#[test]
fn with_an_empty_source_no_value_is_usable() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let ctx = s.assuming("x^2=2", b)?;
    for goal in [Goal::Strict, Goal::Derivative] {
        let source = "(x^2-2)/(x^2-2)";
        let r = if goal == Goal::Strict {
            ctx.simplify(source, b)?
        } else {
            ctx.differentiate(source, b)?
        };
        assert_eq!(r.value(), None);
        assert_eq!(r.domain_check().status(), Status::Certified);
        assert_eq!(
            r.status(),
            if goal == Goal::Strict {
                Status::Certified
            } else {
                Status::Unknown
            }
        );
        let proof = r.export(b)?;
        let c = ctx.verify_derivation_certificate(r.submission(), &proof, b)?;
        assert!(!c.accepted());
        let DerivationCheck::Rewrite(copy) = c else {
            return Err("expected rewrite".into());
        };
        assert_eq!(copy, r);
    }
    Ok(())
}

#[test]
fn a_guard_about_a_different_coordinate_is_valid_only_on_its_system() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let scope = s.restrict("y=x^2", &["x", "y"], b)?;
    let c = scope.check_rewrite("1/(1/(x^2-2))", "x^2-2", &[r"y\ne2"], b)?;
    let proof = c.export(b)?;
    let input = c.submission();
    assert!(
        scope
            .verify_derivation_certificate(input, &proof, b)?
            .accepted()
    );
    let other = s.restrict("y=x", &["x", "y"], b)?;
    assert!(
        other
            .verify_derivation_certificate(input, &proof, b)
            .is_err()
    );
    let mut e: Value = serde_json::from_str(&proof)?;
    e["submission"]["goal"] = json!("derivative");
    assert!(
        scope
            .verify_derivation_certificate(
                &serde_json::from_value(e["submission"].clone())?,
                &e.to_string(),
                b
            )
            .is_err()
    );
    Ok(())
}

#[test]
fn store_expanded_formula_arguments_without_executing_them_on_replay() -> Result {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let run = s.define("f(z)", "z^2-2", Timing::Captured, b)?;
    let c = run.check_rewrite("f(x)/f(x)", "1", &[r"f(x)\ne0"], b)?;
    let other =
        s.define("f(z)", "f(z)", Timing::Delayed, b)?
            .define("x", "0", Timing::Captured, b)?;
    let input = c.submission();
    let proof = c.export(b)?;
    assert!(
        other
            .verify_derivation_certificate(input, &proof, b)?
            .accepted()
    );
    assert_eq!(c.guards(), &[r"x^{2} - 2 \ne 0"]);
    Ok(())
}
