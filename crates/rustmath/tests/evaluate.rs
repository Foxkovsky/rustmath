use rustmath::{Computation, Interpretation, Profile, Result, Session, Status, Timing};

#[test]
fn report_each_mapped_value_and_its_own_checked_claim() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let s = s.define("f(x)", "x^2+1", Timing::Captured, b)?;
    let result = s.evaluate(r"\operatorname{map}(f,\operatorname{list}(1,2,3))", b)?;
    assert_eq!(result.expansion.bindings, ["f"]);
    let Computation::List(items) = result.result else {
        return Err(rustmath::Error::Invariant("expected list"));
    };
    assert_eq!(items.len(), 3);
    for (item, expected) in items.iter().zip(["2", "5", "10"]) {
        let Computation::Scalar(value) = item else {
            return Err(rustmath::Error::Invariant("expected scalar"));
        };
        assert_eq!(value.value(), Some(expected));
        assert_eq!(value.status(), Status::Certified);
    }
    Ok(())
}

#[test]
fn preserve_symbolic_inputs_and_separate_predicates_from_sign_facts() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    assert!(matches!(
        s.evaluate(r"\sin(x)", b)?.result,
        Computation::Symbolic(_)
    ));
    assert!(matches!(
        s.evaluate(r"\sqrt{x}", b)?.result,
        Computation::Signs(_)
    ));
    let Computation::Predicate(proof) = s.evaluate("x^2=4", b)?.result else {
        return Err(rustmath::Error::Invariant("expected predicate"));
    };
    assert_eq!(proof.conclusion().solutions.as_deref(), Some(r"\{-2,2\}"));
    Ok(())
}

#[test]
fn evaluation_cannot_expand_a_captured_variable_twice() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let s = s
        .define("f(x)", "x+a", Timing::Captured, b)?
        .define("a", "5", Timing::Captured, b)?;
    assert!(matches!(
        s.evaluate("f", b)?.result,
        Computation::Symbolic(_)
    ));
    let Computation::Scalar(proof) = s.evaluate("f(1)", b)?.result else {
        return Err(rustmath::Error::Invariant("expected scalar"));
    };
    assert_eq!(proof.value(), Some("a + 1"));
    Ok(())
}
