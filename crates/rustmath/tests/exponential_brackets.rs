//! Signs certified without representing an unreachable logarithmic root.
use rustmath::{Query, Session, Status};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn non_integral_thresholds_outside_the_exponent_image() -> Result {
    let s = Session::default();
    for (input, domain, answer) in [
        (r"(\frac{1}{2})^{x^2-2}>6", r"\mathbb{R}", r"\varnothing"),
        (r"2^{x^2}>\frac{3}{4}", r"\mathbb{R}", r"\mathbb{R}"),
        (r"\frac{1}{3^{x^2+2}-7}>0", r"\mathbb{R}", r"\mathbb{R}"),
        (
            r"2^{\frac{(x+1)^2}{4x}}<\frac{3}{2}",
            r"(-\infty,0) \cup (0,\infty)",
            r"(-\infty,0)",
        ),
        (
            r"2^{\frac{(x+1)^2}{4x}}=\frac{3}{2}",
            r"(-\infty,0) \cup (0,\infty)",
            r"\varnothing",
        ),
        (
            r"\sqrt{2^{x^2}-\frac{3}{4}}>0",
            r"\mathbb{R}",
            r"\mathbb{R}",
        ),
    ] {
        let b = &mut s.budget();
        let c = s
            .solve(input, b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        assert_eq!(c.conclusion().status, Status::Certified, "{input}");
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
fn an_open_gap_never_consumes_the_endpoint_roots() -> Result {
    // On x≠0 the exponent has image (-∞,0] ∪ [1,∞). For t=2^f
    // this polynomial is (t-1)^2(t-2)(2t-3), with roots at both
    // reachable endpoints as well as a root inside the missing gap.
    let s = Session::default();
    let t = r"(2^{\frac{(x+1)^2}{4x}})";
    let input = format!("2{t}^4-11{t}^3+22{t}^2-19{t}+6=0");
    let b = &mut s.budget();
    let c = s.solve(&input, b)?;
    assert_eq!(c.conclusion().solutions.as_deref(), Some(r"\{-1,1\}"));
    let mut wire: serde_json::Value = serde_json::from_str(&c.export(b)?)?;
    assert_eq!(wire["witness"]["levels"], serde_json::json!(["1/2", "1"]));
    let q = || Query::solve(&c.statement().left);
    s.verify_certificate(q(), &wire.to_string(), b)?;
    for levels in [
        serde_json::json!(["1/2"]),
        serde_json::json!(["1"]),
        serde_json::json!(["-1/2", "1"]),
    ] {
        wire["witness"]["levels"] = levels;
        assert!(
            s.verify_certificate(q(), &wire.to_string(), &mut s.budget())
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn odd_interior_multiplicity_and_cancelled_endpoint_poles() -> Result {
    let s = Session::default();
    let t = r"(2^{\frac{(x+1)^2}{4x}})";
    // (t-1)^2 (2t-3)^3
    let eq = format!("8{t}^5-52{t}^4+134{t}^3-171{t}^2+108{t}-27=0");
    let cancelled = format!(r"\frac{{{t}-1}}{{{t}-1}}=1");
    let punctured = r"(-\infty,-1) \cup (-1,0) \cup (0,\infty)";
    for (input, domain, answer) in [
        (eq, r"(-\infty,0) \cup (0,\infty)", r"\{-1\}"),
        (cancelled, punctured, punctured),
    ] {
        let b = &mut s.budget();
        let c = s.solve(&input, b)?;
        assert_eq!(c.conclusion().solutions.as_deref(), Some(answer));
        assert_eq!(c.conclusion().domain, domain);
        s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?;
    }
    Ok(())
}

#[test]
fn a_reachable_or_unresolved_root_cannot_be_a_hole() {
    let s = Session::default();
    for input in [
        r"2^{x^2}>3",
        r"\frac{2^{x^2}-3}{2^{x^2}-3}=1",
        r"2^{\frac{(x+1)^2}{8x}}<\frac{3}{2}",
        // Three distinct roots 5/4, 3/2, 7/4 in one gap.
        r"32(2^{x^2})^3-144(2^{x^2})^2+214(2^{x^2})-105<0",
    ] {
        assert!(s.solve(input, &mut s.budget()).is_err(), "{input}");
    }
}

#[test]
fn guarded_subtractions_preserve_original_domains_and_optional_absolute_value_signs() -> Result {
    let s = Session::default();
    for (input, sol) in [
        (r"|7^x-3|=7^x+1", r"\{0\}"),
        (r"|-4^x+2^{x+5}-150|=150", r"\{5\}"),
        (r"4\cdot25^{\sqrt{x}}-23\cdot5^{\sqrt{x}}+15=0", r"\{1\}"),
    ] {
        let b = &mut s.budget();
        let c = s.solve(input, b)?;
        assert_eq!(c.conclusion().solutions.as_deref(), Some(sol));
        s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?;
    }
    for input in [r"|7^x-3|=0", r"\frac{7}{9^x-2}\ge\frac{2}{3^x-1}"] {
        assert!(
            matches!(
                s.solve(input, &mut s.budget()),
                Err(rustmath::Error::Unsupported(_))
            ),
            "{input}"
        );
    }
    Ok(())
}
