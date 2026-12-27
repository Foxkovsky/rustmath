use rustmath::{
    Budget, CertError, CheckedValue, Error, Interpretation, PointResult, Profile, Rational, Result,
    Session, Status, Timing,
};

fn replay(s: &Session, v: &CheckedValue, b: &mut Budget) -> Result<()> {
    let q = v.statement();
    let wire = v.export(b)?;
    let checked = s.verify_value_certificate(&q.left, q.at.as_str(), &wire, b)?;
    assert_eq!(&checked, v);
    assert_eq!(v.conclusion().status, Status::Certified);
    Ok(())
}

#[test]
fn two_algebraic_substitutions_start_from_checked_solutions() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let solved = s.solve(r"x^2=2\land x>0", b)?;
    let Some(points) = solved.finite_solutions(b)? else {
        return Err(Error::Invariant("expected finite roots"));
    };
    let [x] = points.as_slice() else {
        return Err(Error::Invariant("expected a single solution"));
    };
    let at = x.latex(b)?;
    let a = s.evaluate_at("1/(x-3)", x, b)?;
    replay(&s, &a, b)?;
    assert_eq!(s.evaluate_at("1/(x-3)", at.as_str(), b)?, a);
    let Some(y) = a.value(b)? else {
        return Err(Error::Invariant("expected an irrational value"));
    };
    let z = s.evaluate_at("1/x+3", &y, b)?;
    replay(&s, &z, b)?;
    let y2 = z.value(b)?.ok_or(Error::Invariant("inverse"))?;
    assert!(x.try_cmp(&y2, b)?.is_eq());
    let PointResult::Value { exact, .. } = &a.conclusion().result else {
        return Err(Error::Invariant("no copyable value"));
    };
    assert_eq!(s.evaluate_at("1/x+3", exact.as_str(), b)?, z);
    Ok(())
}

#[test]
fn false_premises_take_precedence_over_a_missing_value() -> Result<()> {
    let b = &mut Budget::default();
    let s = Session::default().assuming("x>0", b)?;
    for (point, result) in [
        (r"\sqrt{2}", PointResult::Undefined),
        (r"-\sqrt{2}", PointResult::OutsideAssumptions),
        ("0", PointResult::OutsideAssumptions),
        (
            r"\frac{1}{2}",
            PointResult::Value {
                value: "1".into(),
                exact: "1".into(),
            },
        ),
    ] {
        let v = s.evaluate_at("(x^2-2)/(x^2-2)", point, b)?;
        assert_eq!(v.conclusion().result, result);
        replay(&s, &v, b)?;
        let wire = v.export(b)?;
        let st = v.statement();
        assert_eq!(
            Session::default().verify_value_certificate(&st.left, st.at.as_str(), &wire, b),
            Err(Error::Evidence(CertError::ClaimMismatch))
        );
    }
    Ok(())
}

#[test]
fn the_point_is_bound_even_when_the_function_is_constant() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let v = s.evaluate_at("42", r"\sqrt{2}", b)?;
    replay(&s, &v, b)?;
    let wire = v.export(b)?;
    for other in [r"-\sqrt{2}", r"\sqrt{3}", "42"] {
        assert_eq!(
            s.verify_value_certificate("42", other, &wire, b),
            Err(Error::Evidence(CertError::ClaimMismatch))
        );
    }
    let tampered = wire.replace(r#""value":"42""#, r#""value":"43""#);
    assert!(
        s.verify_value_certificate("42", r"\sqrt{2}", &tampered, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn local_t_is_independent_of_definitions_and_cancellation() -> Result<()> {
    let blank = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut blank.budget();
    let s = blank.define("t", "100", Timing::Captured, b)?.define(
        "f(u)",
        "(u^2-1)/(u-1)",
        Timing::Delayed,
        b,
    )?;
    let v = s.evaluate_at("f(x)", r"\operatorname{Root}(2t-2,(0,2))", b)?;
    assert_eq!(v.conclusion().result, PointResult::Undefined);
    replay(&blank, &v, b)?;
    let eval = s.evaluate_at("x^3", r"\operatorname{Root}(t^3-2,(1,2))", b)?;
    let r = eval
        .value(b)?
        .ok_or(Error::Invariant("expected a rational value"))?;
    assert_eq!(r.as_rational(), Some(&Rational::ratio(2, 1)?));
    replay(&blank, &eval, b)
}

#[test]
fn malformed_points_cannot_be_used_even_to_evaluate_zero() {
    let s = Session::default();
    for at in [
        r"\sqrt{-1}",
        r"\operatorname{Root}(t^2-1,(-2,2))",
        r"\operatorname{Root}(t^3-t,(-2,2))",
        r"\operatorname{Root}(t^2-1,(1,2))",
        r"\operatorname{Root}(t^2-1,(2,1))",
        r"\operatorname{Root}((t-1)^2/(t-1),(0,2))",
        r"\operatorname{Root}(x-1,(0,2))",
        r"\operatorname{Root}(t-1,(t-t,2))",
        r"\operatorname{Root}((t-1)^2,(0,2))",
        "t-t",
        "1/0",
    ] {
        assert!(s.evaluate_at("0", at, &mut s.budget()).is_err(), "{at}");
    }
}
