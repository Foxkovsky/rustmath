use rustmath::{Error, Goal, Query, Result, Session, Status};

#[test]
fn eliminating_a_radical_does_not_restore_forbidden_points() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let a = r"(\sqrt{x})^2=0";
    let x = s.run(Query::compare(Goal::Solutions, a, "x=0"), &mut b)?;
    assert_eq!(x.conclusion().status, Status::Certified);
    let strict = s.check_equivalence(a, "x=0", &mut b)?;
    assert_eq!(strict.conclusion().status, Status::Disproved);
    assert_eq!(strict.conclusion().domain, r"[0,\infty)");
    let lost = s.run(
        Query::compare(Goal::Solutions, r"(\sqrt{x})^2=-1", "x=-1"),
        &mut b,
    )?;
    assert_eq!(lost.conclusion().status, Status::Disproved);
    assert_eq!(lost.conclusion().extra.as_deref(), Some(r"\{-1\}"));
    assert!(s.affine_equation(a, &mut b)?.is_none());
    assert!(matches!(
        s.simplify(r"(\sqrt{x})^2", &mut b),
        Err(Error::Unsupported(_))
    ));
    Ok(())
}

#[test]
fn signs_and_poles_survive_positive_zero_and_negative_even_exponents() -> Result<()> {
    let s = Session::default();
    for (f, d) in [
        (r"(\sqrt{-x})^4", r"(-\infty,0]"),
        (r"(\sqrt{x})^0", r"(0,\infty)"),
        (r"(\sqrt{x})^{-2}", r"(0,\infty)"),
        (r"(\sqrt{\frac{x}{x-1}})^2", r"(-\infty,0] \cup (1,\infty)"),
        (r"|\frac{x-1}{x-1}|^2", r"(-\infty,1) \cup (1,\infty)"),
        (r"(\sqrt{\frac{x}{x}})^2", r"(-\infty,0) \cup (0,\infty)"),
        (r"0\cdot(\sqrt{x})^2", r"[0,\infty)"),
        (r"(\sqrt{-1})^2", r"\varnothing"),
    ] {
        let mut b = s.budget();
        let sign = s.run(Query::sign(f), &mut b)?;
        assert_eq!(sign.conclusion().domain, d, "{f}");
        let verified = s.verify_certificate(Query::sign(f), &sign.export(&mut b)?, &mut b)?;
        assert_eq!(sign, verified);
    }
    Ok(())
}

#[test]
fn holes_and_multiplicity_are_independently_replayed() -> Result<()> {
    let s = Session::default();
    for (a, d) in [
        ("|x|^2", "x^2"),
        ("|x-1|^{-4}", "(x-1)^{-4}"),
        (r"(\sqrt{x^2})^2", "x^2"),
        (r"(\sqrt{x})^2 + 1", r"(\sqrt{x})^2 - x + (x+1)"),
    ] {
        let c = s.check_equivalence(a, d, &mut s.budget())?;
        assert_eq!(c.conclusion().status, Status::Certified);
    }
    let f = r"(\sqrt{x})^2";
    let right = s.check_equivalence(f, "x", &mut s.budget())?;
    let mut bad = right.into_certificate();
    bad.witness.basis = vec!["1".into()];
    bad.witness.points.clear();
    let json = serde_json::to_string(&bad).map_err(|_| Error::Invariant("malformed fixture"))?;
    assert!(
        s.verify_certificate(Query::compare(Goal::Strict, f, "x"), &json, &mut s.budget())
            .is_err()
    );
    Ok(())
}
