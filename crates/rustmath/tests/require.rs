use rustmath::{Goal, Query, Result, Session, Status};

#[test]
fn unused_scalar_inputs_preserve_their_domains() -> Result<()> {
    let s = Session::default();
    for (input, expected) in [
        (r"\operatorname{require}(1,\frac{1}{x})", r"\frac{x}{x}"),
        (
            r"\operatorname{require}(x,\frac{1}{x-1},\frac{x}{x})",
            r"\frac{x^2(x-1)}{x\cdot(x-1)}",
        ),
        (r"\operatorname{require}(x,\sqrt{x})", r"(\sqrt{x})^2"),
        (r"\operatorname{require}(x=1,\frac{1}{x})", r"\frac{x}{x}=x"),
        (r"\operatorname{require}(1,\frac{x}{x-x})", r"\frac{1}{0}"),
    ] {
        let mut b = s.budget();
        let q = Query::compare(Goal::Strict, input, expected);
        let c = s.run(q, &mut b)?;
        assert_eq!(c.conclusion().status, Status::Certified, "{input}");
        s.verify_certificate(q, &c.export(&mut b)?, &mut b)?;
    }
    Ok(())
}

#[test]
fn normalization_and_calculus_require_strict_inputs_too() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let expr = r"\operatorname{require}(1,\frac{x}{x})";
    let reduced = s.simplify(expr, &mut b)?;
    let derived = s.differentiate(expr, &mut b)?;
    assert_eq!(reduced.value(), Some("1"));
    assert_eq!(derived.value(), Some("0"));
    assert!(!derived.guards().is_empty());
    assert_eq!(reduced.domain(), derived.domain());
    assert_eq!(reduced.domain(), r"(-\infty,0) \cup (0,\infty)");
    assert!(
        s.simplify(r"\operatorname{require}(1,\sqrt{x})", &mut b)
            .is_err()
    );
    Ok(())
}
