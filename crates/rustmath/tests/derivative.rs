use rustmath::{Error, Goal, Query, Result, Session, Status};

#[test]
fn derivative_respects_the_original_domain_before_cancellation() -> Result<()> {
    let s = Session::default();
    for (f, d) in [
        (r"\frac{x}{x}", "0"),
        (r"\frac{1}{\frac{1}{x}}", "1"),
        (r"\frac{x^2}{x}", "1"),
        ("x^0", "0"),
        (r"\frac{x^3}{x}", "2x"),
    ] {
        let mut b = s.budget();
        let check = s.differentiate(f, &mut b)?;
        assert_eq!(check.goal(), Goal::Derivative);
        assert_eq!(check.status(), Status::Certified, "{f}");
        assert_eq!(check.domain(), r"(-\infty,0) \cup (0,\infty)");
        assert!(!check.guards().is_empty());
        assert_eq!(
            s.check_derivative(f, d, &[], &mut b)?.status(),
            Status::Disproved
        );
        let explicit = s.check_derivative(f, d, &[r"x\ne 0"], &mut b)?;
        assert_eq!(explicit.status(), Status::Certified);
        assert_eq!(
            s.run(Query::derivative(f, d), &mut b)?.conclusion().status,
            Status::Disproved
        );
        let proof = check
            .equality_check()
            .ok_or(Error::Invariant("no derivative proof"))?;
        let scoped = s.assuming(&check.guards()[0], &mut b)?;
        let value = check
            .value()
            .ok_or(Error::Invariant("missing derivative value"))?;
        let fresh = scoped.run(Query::derivative(f, value), &mut b)?;
        assert_eq!(
            fresh.certificate().request,
            proof.certificate().request,
            "source {f}, guards {:?}",
            check.guards()
        );
        scoped.verify_certificate(Query::derivative(f, value), &proof.export(&mut b)?, &mut b)?;
    }
    Ok(())
}

#[test]
fn restricted_context_is_applied_after_differentiating() -> Result<()> {
    let s = Session::default();
    for (a, f, d, status) in [
        ("x=0", "x", "1", Status::Certified),
        ("x=0", "x", "0", Status::Disproved),
        ("x=0", "x^2", "0", Status::Certified),
        ("x=0", r"\frac{x^2}{x}", "1", Status::Disproved),
        ("x>0", "x^2", r"\frac{2x^2}{x}", Status::Certified),
        (r"x\ge0", "x^2", r"\frac{2x^2}{x}", Status::Disproved),
        ("x<0", r"\frac{1}{x}", r"-\frac{1}{x^2}", Status::Certified),
        (
            "x=1",
            r"\frac{1}{x-1}",
            r"\frac{-1}{(x-1)^2}",
            Status::Unknown,
        ),
    ] {
        let mut b = s.budget();
        let scoped = s.assuming(a, &mut b)?;
        let result = scoped.run(Query::derivative(f, d), &mut b)?;
        assert_eq!(result.conclusion().status, status, "{a}, {f}, {d}");
    }
    assert_eq!(
        s.check_derivative("x^2", "2x", &["x>0"], &mut s.budget())?
            .status(),
        Status::Disproved
    );
    let at_zero = s.assuming("x=0", &mut s.budget())?;
    let empty = at_zero.differentiate(r"\frac{x}{x}", &mut s.budget())?;
    assert_eq!(empty.status(), Status::Unknown);
    assert_eq!(empty.value(), None);
    Ok(())
}

#[test]
fn value_and_derivative_evidence_are_not_interchangeable() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let f = r"\frac{x-2}{2x+1}";
    let d = r"\frac{5}{(2x+1)^2}";
    let query = Query::derivative(f, d);
    let proof = s.run(query, &mut b)?;
    assert_eq!(proof.conclusion().status, Status::Certified);
    let data = proof.export(&mut b)?;
    assert!(
        s.verify_certificate(Query::compare(Goal::Strict, f, d), &data, &mut b)
            .is_err()
    );
    assert!(
        s.verify_certificate(Query::derivative(f, "0"), &data, &mut b)
            .is_err()
    );
    let mut tampered = proof.into_certificate();
    tampered.report.cells[0].admitted = false;
    let data =
        serde_json::to_string(&tampered).map_err(|_| Error::Invariant("encoding fixture"))?;
    assert!(s.verify_certificate(query, &data, &mut b).is_err());
    assert!(s.verify_step(query, None, &mut b).is_err());
    Ok(())
}

#[test]
fn never_claim_derivatives_across_a_radical_boundary() -> Result<()> {
    let s = Session::default();
    for f in [r"\sqrt{x}", r"(\sqrt{x})^2", r"(x^{\frac12})^2", "|x|"] {
        assert!(s.differentiate(f, &mut s.budget()).is_err());
    }
    let mut b = s.budget();
    let f = r"(\sqrt{x})^2";
    let c = s.check_equivalence(f, "1", &mut b)?;
    let mut fake = c.into_certificate();
    fake.request.goal = Goal::Derivative;
    let data = serde_json::to_string(&fake).map_err(|_| Error::Invariant("encoding"))?;
    assert!(
        s.verify_certificate(Query::derivative(f, "1"), &data, &mut b)
            .is_err()
    );
    let empty = s.differentiate(r"\frac{1}{x-x}", &mut s.budget())?;
    assert_eq!(empty.status(), Status::Unknown);
    assert!(empty.value().is_none());
    Ok(())
}

#[test]
fn independently_derived_linear_fractional_family() -> Result<()> {
    let s = Session::default();
    for a in -2..=2 {
        for b in -2..=2 {
            for c in [-2, -1, 1, 2] {
                for d in -2..=2 {
                    let f = format!(r"\frac{{{a}x+({b})}}{{{c}x+({d})}}");
                    let v = a * d - b * c;
                    let exact = format!(r"\frac{{{v}}}{{({c}x+({d}))^2}}");
                    let wrong = format!(r"\frac{{{}}}{{({c}x+({d}))^2}}", v + 1);
                    let mut budget = s.budget();
                    for (candidate, status) in
                        [(exact, Status::Certified), (wrong, Status::Disproved)]
                    {
                        let found = s.run(Query::derivative(&f, &candidate), &mut budget)?;
                        assert_eq!(found.conclusion().status, status, "{f} => {candidate}");
                    }
                    assert_eq!(
                        s.differentiate(&f, &mut budget)?.status(),
                        Status::Certified
                    );
                }
            }
        }
    }
    Ok(())
}
