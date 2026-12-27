use rustmath::{
    Budget, CertError, Error, Goal, Interpretation, Limits, Profile, Query, Resource, Result,
    Session, State, Status,
};

const EMPTY: &str = r"\varnothing";
const REAL: &str = r"\mathbb{R}";

#[test]
fn exact_solutions_and_endpoints_survive_replay() -> Result<()> {
    let s = Session::default();
    for (input, expected) in [
        ("3x-1=0", r"\{\frac{1}{3}\}"),
        ("-x=0.25", r"\{-\frac{1}{4}\}"),
        ("3x-1=3x", EMPTY),
        ("0x=0", REAL),
        ("x^2-5x+6=0", r"\{2,3\}"),
        ("3x^3-7x^2+3x-7=0", r"\{\frac{7}{3}\}"),
        (r"\frac{(5t-2)^3(7t+9)}{5t-2}=0", r"\{-\frac{9}{7}\}"),
        (
            r"(2z+7)(5z-2)(3z-8)=0",
            r"\{-\frac{7}{2},\frac{2}{5},\frac{8}{3}\}",
        ),
        ("(x+3)^2=0", r"\{-3\}"),
        ("x^2=2", r"\{-\sqrt{2},\sqrt{2}\}"),
        ("3x^3-7x^2-6x+14=0", r"\{-\sqrt{2},\sqrt{2},\frac{7}{3}\}"),
        ("x^2+2x=1", r"\{-1-\sqrt{2},-1+\sqrt{2}\}"),
        ("-2<x<4", "(-2,4)"),
        (r"1\leq x^2<4", r"(-2,-1] \cup [1,2)"),
        (r"x^2\ge 0", REAL),
        (r"\frac{x^2-1}{x-1}=x+1", r"(-\infty,1) \cup (1,\infty)"),
        (
            r"\frac{1}{\frac{x-2}{x+1}}\ge 0",
            r"(-\infty,-1) \cup (2,\infty)",
        ),
        (r"\sqrt{x+2}=x", r"\{2\}"),
        (r"\sqrt{x+2}>x", "[-2,2)"),
        (r"\sqrt{\frac{1}{x}}\le \sqrt{x}", r"[1,\infty)"),
        (
            r"\sqrt{\frac{x}{x-1}}\le \left|\frac{x}{x-1}\right|",
            r"\{0\} \cup (1,\infty)",
        ),
        (r"\left|\frac{x^2-1}{x-1}\right|\le 2", "[-3,1)"),
        (r"|x^0|=\sqrt{x^0}", r"(-\infty,0) \cup (0,\infty)"),
        (r"x\in\mathbb{R}", REAL),
        (r"\begin{cases}x^2=4\\ x>0\end{cases}", r"\{2\}"),
    ] {
        let mut b = s.budget();
        let checked = s
            .solve(input, &mut b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        let answer = checked.conclusion();
        assert_eq!(answer.status, Status::Certified, "{input}");
        assert_eq!(answer.solutions.as_deref(), Some(expected), "{input}");
        let json = checked.export(&mut b)?;
        let canonical = Query::solve(&checked.statement().left);
        assert_eq!(
            s.verify_certificate(canonical, &json, &mut b)?,
            checked,
            "{input}"
        );
    }
    Ok(())
}

#[test]
fn equality_lost_points_and_guarded_cancellation() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let input = r"\frac{x}{x}";
    let strict = s.check_equivalence(input, "1", &mut b)?;
    let c = strict.conclusion();
    assert_eq!(c.status, Status::Disproved);
    let at = c
        .counterexample
        .as_ref()
        .ok_or(Error::Invalid("expected a witness"))?;
    assert_eq!(at.point, "0");
    assert_eq!((at.left, at.right), (State::Undefined, State::Defined));
    let common = s.run(Query::compare(Goal::Common, input, "1"), &mut b)?;
    assert_eq!(common.conclusion().status, Status::Certified);
    assert_ne!(
        common.conclusion().right_domain.as_ref(),
        Some(&common.conclusion().domain)
    );
    let child = s.assuming(r"x\ne 0", &mut b)?;
    let guarded = child.check_equivalence(input, "1", &mut b)?;
    assert_eq!(guarded.conclusion().status, Status::Certified);
    assert!(s.context().assumptions().is_empty());
    assert_eq!(child.context().assumptions().len(), 1);
    Ok(())
}

#[test]
fn proof_binds_scope_original_operands_and_conclusion() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let q = Query::compare(Goal::Implies, "x=1", "x^2=x");
    let checked = s.run(q, &mut b)?;
    let json = checked.export(&mut b)?;
    for invalid in [
        Query::compare(Goal::Solutions, "x=1", "x^2=x"),
        Query::compare(Goal::Implies, "x^2=x", "x=1"),
        Query::solve("x^2=x"),
    ] {
        assert_eq!(
            s.verify_certificate(invalid, &json, &mut b),
            Err(Error::Evidence(CertError::ClaimMismatch))
        );
    }
    let cas = Session::new(Interpretation::Programmable, Profile::Interactive);
    let child = s.assuming("x>0", &mut b)?;
    for other in [cas, child] {
        assert_eq!(
            other.verify_certificate(q, &json, &mut b),
            Err(Error::Evidence(CertError::ClaimMismatch))
        );
    }
    let mutated = json.replacen(r#""admitted":true"#, r#""admitted":false"#, 1);
    assert_eq!(
        s.verify_certificate(q, &mutated, &mut b),
        Err(Error::Evidence(CertError::ConclusionMismatch))
    );
    Ok(())
}

#[test]
fn directional_obligations_distinguish_lost_and_extra_roots() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    for (a, d, lost, extra) in [
        ("x^2=x", "x=1", r"\{0\}", EMPTY),
        ("x^2=4", "x=2", r"\{-2\}", EMPTY),
        (r"\sqrt{x+2}=x", "x+2=x^2", EMPTY, r"\{-1\}"),
        ("x=1", "x=2", r"\{1\}", r"\{2\}"),
        ("x^2=2", r"x=\sqrt{2}", r"\{-\sqrt{2}\}", EMPTY),
    ] {
        let out = s.run(Query::compare(Goal::Solutions, a, d), &mut b)?;
        assert_eq!(out.conclusion().status, Status::Disproved);
        assert_eq!(out.conclusion().lost.as_deref(), Some(lost));
        assert_eq!(out.conclusion().extra.as_deref(), Some(extra));
        let forward = s.run(Query::compare(Goal::Implies, a, d), &mut b)?;
        assert_eq!(
            forward.conclusion().status == Status::Certified,
            lost == EMPTY
        );
    }
    Ok(())
}

#[test]
fn no_evidence_from_vacuous_common_domain_or_inconsistent_premises() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let result = s.run(Query::compare(Goal::Common, r"\frac{1}{0}", "1"), &mut b)?;
    assert_eq!(result.conclusion().status, Status::Unknown);
    assert_eq!(result.conclusion().reason, Some("no_common_domain"));
    let branch = s.assuming("x>0", &mut b)?.assuming("x<0", &mut b)?;
    let answer = branch.solve("x=1", &mut b)?;
    assert_eq!(answer.conclusion().status, Status::Unknown);
    assert_eq!(answer.conclusion().reason, Some("inconsistent_assumptions"));
    let nowhere = s.solve("0^0=1", &mut b)?;
    assert_eq!(nowhere.conclusion().domain, EMPTY);
    assert_eq!(nowhere.conclusion().solutions.as_deref(), Some(EMPTY));
    Ok(())
}

#[test]
fn sign_sets_include_exact_algebraic_boundaries() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let result = s.run(Query::sign("t^2-2"), &mut b)?;
    assert_eq!(result.statement().variable, "t");
    let signs = result
        .conclusion()
        .signs
        .as_ref()
        .ok_or(Error::Invalid("missing signs"))?;
    assert_eq!(
        signs.positive,
        r"(-\infty,-\sqrt{2}) \cup (\sqrt{2},\infty)"
    );
    assert_eq!(signs.zero, r"\{-\sqrt{2},\sqrt{2}\}");
    assert_eq!(signs.negative, r"(-\sqrt{2},\sqrt{2})");
    let result = s.solve("x^3-x-1=0", &mut b)?;
    assert!(
        result
            .conclusion()
            .solutions
            .as_ref()
            .is_some_and(|v| v.contains(r"\operatorname{Root}"))
    );
    Ok(())
}

#[test]
fn invalid_requests_and_interruption_are_distinct_from_a_mathematical_verdict() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    assert!(matches!(
        s.solve("x+y=1", &mut b),
        Err(Error::Unsupported(_))
    ));
    assert!(matches!(s.solve("x", &mut b), Err(Error::Invalid(_))));
    assert!(matches!(
        s.solve(r"\sin(x)=0", &mut b),
        Err(Error::Unsupported(_))
    ));
    assert!(matches!(s.solve("f(x)=0", &mut b), Err(Error::Parse(_))));
    assert!(s.assuming("x+2", &mut b).is_err());
    assert!(s.for_variable("x+2", &mut b).is_err());
    let mut tiny = Budget::new(Limits {
        operations: 3,
        ..Limits::default()
    });
    assert_eq!(
        s.solve("x^2=2", &mut tiny),
        Err(Error::Resource(Resource::Operations))
    );
    b.cancellation().cancel();
    assert_eq!(
        s.solve("x^2=2", &mut b),
        Err(Error::Resource(Resource::Cancelled))
    );
    Ok(())
}

#[test]
fn school_mixed_values_and_negated_groups_change_the_solution() -> rustmath::Result<()> {
    let s = rustmath::Session::default();
    for (source, expected) in [
        (r"x-2\frac{1}{3}=0", r"\{\frac{7}{3}\}"),
        (r"x-2\cdot\frac{1}{3}=0", r"\{\frac{2}{3}\}"),
        (r"x=-2\frac{1}{3}", r"\{-\frac{7}{3}\}"),
        (r"x=-{2x+9}", r"\{-3\}"),
    ] {
        let b = &mut s.budget();
        let check = s.solve(source, b)?;
        assert_eq!(
            check.conclusion().solutions.as_deref(),
            Some(expected),
            "{source}"
        );
        assert_eq!(
            s.verify_certificate(rustmath::Query::solve(source), &check.export(b)?, b)?,
            check
        );
    }
    Ok(())
}
