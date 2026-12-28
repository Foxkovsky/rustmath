//! Relational proofs retain every point of the original system.
use rustmath::{
    Budget, Chain, ChainIssue, Goal, Limits, Link, LinkCheck, Query, Reason, ReasonStatus, Result,
    Session, Status,
};

const XY: &[&str] = &["x", "y"];
const TWO: &str = r"\begin{cases}xy=0\\x+y=1\end{cases}";
const PARABOLAS: &str = "(y-x^2)(x-y^2)=0";

fn step(from: usize, to: &str) -> Link {
    Link::Step {
        from,
        to: to.into(),
        goal: None,
        when: None,
        reason: None,
    }
}

fn case(when: &str, to: &str) -> Link {
    Link::Step {
        when: Some(when.into()),
        from: 0,
        to: to.into(),
        goal: None,
        reason: None,
    }
}

fn chain(start: &str, steps: Vec<Link>) -> Chain {
    Chain {
        start: start.into(),
        steps,
        answer: None,
        goal: None,
    }
}

#[test]
fn disconnected_components_distinguish_partial_functions_and_invertibility() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(TWO, XY, b)?;
    for (goal, left, right, status) in [
        (Goal::Common, "x/x", "1", Status::Certified),
        (Goal::Strict, "x/x", "1", Status::Disproved),
        (Goal::Common, "1/x", "1/y", Status::Unknown),
        (Goal::Strict, "1/x", "1/y", Status::Disproved),
        (Goal::Solutions, "xy=0", "y=0", Status::Disproved),
    ] {
        let c = s.verify_step(Query::compare(goal, left, right), None, b)?;
        assert_eq!(c.statement().conclusion().status(), status);
        assert_eq!(c.accepted(), status == Status::Certified);
    }
    let q = Query::compare(Goal::Solutions, "x=0", "x^2=0");
    let reason = Reason::Multiply { factor: "x".into() };
    let c = s.verify_step(q, Some(&reason), b)?;
    assert!(!c.accepted());
    assert_eq!(c.statement().conclusion().status(), Status::Certified);
    assert_eq!(c.reason(), ReasonStatus::UnmetCondition);
    let ob = &c.obligations()[0];
    assert_eq!(ob.kind, "nonzero_factor");
    let p = ob
        .proof
        .counterexample_point(b)?
        .ok_or(rustmath::Error::Invariant("no factor witness"))?;
    assert_eq!(
        p.iter()
            .map(|x| x.as_rational().cloned())
            .collect::<Vec<_>>(),
        [0, 1].map(rustmath::Rational::from).map(Some)
    );
    Ok(())
}

#[test]
fn coverage_checks_points_even_when_their_image_is_unchanged() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let section = r"\begin{cases}x+y=1\\(t^2-1)(x-y)=0\end{cases}";
    let s = Session::default().restrict(section, &["t", "x", "y"], b)?;
    let mut c = chain("x-y=1", vec![case("t=1", "x=1")]);
    let r = s.verify_chain(&c, b)?;
    assert_eq!(r.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
    let coverage = &r.cases()[0].coverage;
    let p = coverage
        .counterexample_point(b)?
        .ok_or(rustmath::Error::Invariant("missing case point"))?;
    assert_eq!(
        p.iter()
            .map(|x| x.as_rational().cloned())
            .collect::<Vec<_>>(),
        [-1, 1, 0].map(rustmath::Rational::from).map(Some)
    );
    c.steps.push(case("t=-1", "y=0"));
    let ok = s.verify_chain(&c, b)?;
    assert!(ok.accepted());
    assert_eq!(ok.endpoint().statement().variables, ["t", "x", "y"]);
    let LinkCheck::Step(a) = &ok.links()[0] else {
        return Err(rustmath::Error::Invariant("no step"));
    };
    assert_eq!(a.statement().statement().assumptions, ["t = 1"]);
    assert!(ok.endpoint().statement().assumptions.is_empty());
    Ok(())
}

#[test]
fn candidate_generation_and_filtering_across_opposite_orientations() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(PARABOLAS, XY, b)?;
    let mut c = chain(
        "y=1",
        vec![Link::Step {
            from: 0,
            goal: Some(Goal::Implies),
            to: "y^2=1".into(),
            when: None,
            reason: Some(Reason::Square {}),
        }],
    );
    let r = s.verify_chain(&c, b)?;
    assert_eq!(r.issue(), Some(ChainIssue::IncompleteDerivation {}));
    let LinkCheck::Step(a) = &r.links()[0] else {
        return Err(rustmath::Error::Invariant("no step"));
    };
    assert!(a.needs_reverse_check());
    c.steps.push(Link::Filter {
        from: 1,
        to: "x^2=1".into(),
    });
    let bad = s.verify_chain(&c, b)?;
    assert_eq!(bad.issue(), Some(ChainIssue::InvalidLink { node: 2 }));
    c.steps[1] = Link::Filter {
        from: 1,
        to: r"y^2=1\land y>0".into(),
    };
    assert!(s.verify_chain(&c, b)?.accepted());
    c.steps[0] = step(0, "y^2=1");
    assert!(s.verify_chain(&c, b).is_err());
    Ok(())
}

#[test]
fn every_side_condition_replays_only_in_its_own_scope() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().assuming("y>0", b)?;
    let plane = s.restrict(PARABOLAS, XY, b)?;
    let q = Query::compare(Goal::Solutions, "x=y", "x/y=1");
    let reason = Reason::Divide {
        divisor: "y".into(),
    };
    let c = plane.verify_step(q, Some(&reason), b)?;
    assert!(c.accepted());
    assert_eq!(c.obligations().len(), 3);
    for proof in std::iter::once(c.statement()).chain(c.obligations().iter().map(|o| &o.proof)) {
        let t = proof.statement();
        let rustmath::SectionTask::Real { goal } = t.goal else {
            return Err(rustmath::Error::Invariant("no real claim"));
        };
        let query = Query {
            goal,
            left: &t.left,
            right: t.right.as_deref(),
        };
        let mut clean = Session::default();
        for a in &t.assumptions {
            clean = clean.assuming_claim(a, b)?;
        }
        let wire = proof.export(b)?;
        assert_eq!(
            &clean.verify_section_certificate(query, &t.section, XY, &wire, b)?,
            proof
        );
        assert!(
            clean
                .verify_section_certificate(query, "x=y", XY, &wire, b)
                .is_err()
        );
        assert!(
            clean
                .verify_section_certificate(query, &t.section, &["y", "x"], &wire, b)
                .is_err()
        );
        assert!(
            Session::default()
                .verify_section_certificate(query, &t.section, XY, &wire, b)
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn an_undefined_guard_is_not_an_exhaustive_split() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict("xy=0", XY, b)?;
    let mut c = chain("y=0", vec![case("1/x>0", "y=0"), case(r"1/x\le0", "y=0")]);
    let r = s.verify_chain(&c, b)?;
    assert_eq!(r.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
    c.steps.push(Link::Exclude {
        from: 0,
        when: "x=0".into(),
    });
    let r = s.verify_chain(&c, b)?;
    assert_eq!(r.issue(), Some(ChainIssue::InvalidLink { node: 3 }));
    c.steps[2] = case("x=0", "y=0");
    assert!(s.verify_chain(&c, b)?.accepted());
    c.steps.push(Link::Exclude {
        from: 0,
        when: "y>0".into(),
    });
    assert!(s.verify_chain(&c, b)?.accepted());
    Ok(())
}

#[test]
fn bad_links_block_only_their_own_descendants() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(TWO, XY, b)?;
    let mut c = chain(
        "xy=0",
        vec![case("x=0", "y=0"), step(1, "y=1"), case("x=1", "y=0")],
    );
    let r = s.verify_chain(&c, b)?;
    assert_eq!(r.issue(), Some(ChainIssue::InvalidLink { node: 1 }));
    assert!(matches!(r.links()[1], LinkCheck::Blocked { ancestor: 1 }));
    assert!(r.links()[2].accepted());
    assert_eq!(r.endpoint().conclusion().status(), Status::Certified);
    c.steps[1] = step(1, "z=1");
    assert!(s.verify_chain(&c, b).is_err());
    c.steps[0] = case("x=0", "y=1");
    c.steps[1] = step(1, "y=1");
    assert!(s.verify_chain(&c, b)?.accepted());
    Ok(())
}

#[test]
fn a_section_requires_distinct_unbound_coordinates_and_a_nonvacuous_claim() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default();
    assert!(s.restrict(TWO, &["x", "x"], b).is_err());
    assert!(s.restrict(TWO, &["x"], b).is_err());
    assert!(s.for_variable("x", b)?.restrict(TWO, XY, b).is_err());
    assert!(s.assuming("t>0", b)?.restrict(TWO, XY, b).is_err());
    let q = Query::compare(Goal::Strict, "x", "x");
    for context in [
        s.restrict(r"\begin{cases}x=0\\x=1\end{cases}", XY, b)?,
        s.assuming("x>1", b)?.restrict(TWO, XY, b)?,
    ] {
        let r = context.verify_step(q, Some(&Reason::Identity {}), b)?;
        assert_eq!(r.statement().conclusion().status(), Status::Unknown);
        assert!(!r.accepted());
    }
    Ok(())
}

#[test]
fn chain_branches_must_cover_both_ordinates_on_a_finite_intersection() -> Result<()> {
    let section = r"\begin{cases}x^2+y^2=2\\x^2+2y^2=3\end{cases}";
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(section, XY, b)?;
    // Coverage concerns solutions of the parent. The diagonal is
    // sufficient for xy=1 and misses two solutions of x²=1.
    let diagonal = chain("xy=1", vec![case("x=y", "x^2=1")]);
    assert!(s.verify_chain(&diagonal, b)?.accepted());
    let mut c = chain("x^2=1", vec![case("x=y", "xy=1")]);
    let r = s.verify_chain(&c, b)?;
    assert_eq!(r.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
    c.steps.push(case(r"x\ne y", "xy=-1"));
    assert!(s.verify_chain(&c, b)?.accepted());
    for (goal, status) in [
        (Goal::Strict, Status::Disproved),
        (Goal::Common, Status::Certified),
    ] {
        let q = Query::compare(goal, "(x+y)/(x+y)", "1");
        assert_eq!(
            s.verify_step(q, None, b)?.statement().conclusion().status(),
            status
        );
    }
    Ok(())
}
