use rustmath::{Computation, Interpretation, Profile, Result, Session, Status, Timing};

#[test]
fn differentiate_a_definition_before_applying_the_actual_argument() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let s = s
        .define("f(z)", r"\frac{z^3}{z}", Timing::Delayed, b)?
        .define("g(t)", r"\operatorname{diff}(f(t),t)", Timing::Captured, b)?;
    let result = s.simplify("g(3)", b)?;
    assert_eq!(result.value(), Some("6"));
    assert_eq!(s.simplify("g(0)", b)?.value(), None);
    let q = s.check_equivalence("g(x)", r"\frac{2x^2}{x}", b)?;
    assert_eq!(q.conclusion().status, Status::Certified);
    let raw = s.check_equivalence("g(x)", "2x", b)?;
    assert_eq!(raw.conclusion().status, Status::Disproved);
    let new = s.define("f(z)", "z^5", Timing::Delayed, b)?;
    assert_eq!(new.simplify("g(3)", b)?.value(), Some("6"));
    let v = new.evaluate(r"\operatorname{diff}(f(x),x)", b)?;
    let Computation::Scalar(d) = v.result else {
        return Err(rustmath::Error::Invariant("expected derivative"));
    };
    assert_eq!(d.value(), Some(r"5 \cdot x^{4}"));
    Ok(())
}

#[test]
fn cannot_lose_holes_inside_simplification_or_differentiation() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    for expression in [
        r"\operatorname{simplify}(x/x)",
        r"\operatorname{diff}(\operatorname{simplify}(x^2/x),x)",
        r"\operatorname{simplify}(\operatorname{diff}(x^2/x,x))",
    ] {
        let q = s.check_equivalence(expression, "x/x", b)?;
        assert_eq!(q.conclusion().status, Status::Certified, "{expression}");
    }
    assert!(s.expand(r"\operatorname{diff}(x,x+1)", b).is_err());
    assert!(s.expand(r"\operatorname{diff}(x+y,x)", b).is_err());
    Ok(())
}

#[test]
fn nested_derivatives_have_distinct_lexical_variables() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let d = s.define(
        "h(t)",
        r"\operatorname{diff}(\operatorname{diff}(t^3,t),t)",
        Timing::Delayed,
        b,
    )?;
    assert_eq!(d.simplify("h(4)", b)?.value(), Some("24"));
    assert_eq!(d.simplify("h(x+1)", b)?.value(), Some(r"6 \cdot x + 6"));
    Ok(())
}
