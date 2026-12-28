//! Proposed edits must keep the original locus and disclose exact witnesses.
use rustmath::{
    Budget, Chain, Change, Error, Goal, Issue, Limits, Link, Query, Reason, Result, ReviewMode,
    Session, Status, StepRepair,
};

const XY: &[&str] = &["x", "y"];
const PAIR: &str = "(y-x^2)(x-y^2)=0";

#[test]
fn an_algebraic_correction_must_distinguish_points_with_the_same_x() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default()
        .assuming("x>0", b)?
        .restrict(PAIR, XY, b)?;
    // The true set has three points at x=√2. The quotient removes only
    // (√2,2). Excluding x=√2 would also discard the two fourth roots.
    let all = "(x^2-2)/(x-1)=0";
    let some = "((x^2-2)(y-x^2))/((x-1)(y-x^2))=0";
    for (a, d, kind, issue) in [
        (all, some, Change::AddMissingSolutions, Issue::LostSolutions),
        (
            some,
            all,
            Change::RemoveExtraSolutions,
            Issue::ExtraSolutions,
        ),
    ] {
        let q = Query::compare(Goal::Solutions, a, d);
        let r = s.review_step(q, None, ReviewMode::Repair, b)?;
        assert!(!r.original.accepted());
        let diag = r.diagnosis.ok_or(Error::Invariant("no diagnosis"))?;
        assert_eq!(diag.issue, issue);
        let witness = diag.witness.ok_or(Error::Invariant("no witness"))?;
        assert_eq!(witness.variables, XY);
        assert!(witness.chart.is_some());
        assert_eq!(witness.coordinates.len(), 2);
        let Some(StepRepair::Replacement {
            change,
            right,
            reason,
            check,
        }) = r.repair
        else {
            return Err(Error::Invariant("no point correction"));
        };
        assert_eq!(change, kind);
        assert!(check.accepted());
        assert_eq!(
            check.statement().statement().section,
            r.original.statement().statement().section
        );
        assert!(
            s.verify_step(Query::compare(Goal::Solutions, a, &right), Some(&reason), b)?
                .accepted()
        );
    }
    Ok(())
}

#[test]
fn a_new_case_restores_the_entire_missing_tuple() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(
        r"\begin{cases}x+y=1\\(t^2-1)(x-y)=0\end{cases}",
        &["t", "x", "y"],
        b,
    )?;
    let c = Chain {
        start: "x-y=1".into(),
        steps: vec![Link::Step {
            from: 0,
            when: Some("t=1".into()),
            to: "x=1".into(),
            goal: None,
            reason: None,
        }],
        answer: Some("x=1".into()),
        goal: None,
    };
    let r = s.review_chain(&c, ReviewMode::Repair, b)?;
    let d = r.diagnosis.ok_or(Error::Invariant("missing diagnosis"))?;
    assert_eq!(d.issue, Issue::MissingCase);
    assert_eq!(d.node, Some(0));
    let w = d.witness.ok_or(Error::Invariant("missing witness"))?;
    assert_eq!(w.coordinates, ["-1", "1", "0"]);
    let fix = r.repair.ok_or(Error::Invariant("missing case repair"))?;
    assert!(fix.check.accepted());
    assert_eq!(fix.change, Change::AddCase);
    assert_eq!(fix.proposed.steps.len(), 2);
    assert!(s.verify_chain(&fix.proposed, b)?.accepted());
    assert!(!s.verify_chain(&c, b)?.accepted());
    Ok(())
}

#[test]
fn guard_repairs_prove_the_source_domain_before_adding_any_assumption() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(PAIR, XY, b)?;
    let q = Query::compare(Goal::Strict, "(y^2-x^2)/(y-x)", "y+x");
    let r = s.review_step(q, None, ReviewMode::Repair, b)?;
    assert_eq!(r.diagnosis.map(|d| d.issue), Some(Issue::ExtendedDomain));
    let Some(StepRepair::Guarded(p)) = r.repair else {
        return Err(Error::Invariant("missing guard"));
    };
    assert_eq!(p.status(), Status::Certified);
    assert!(p.domain_check().statement().assumptions.is_empty());
    let eq = p
        .equality_check()
        .ok_or(Error::Invariant("no equality check"))?;
    assert!(!eq.statement().assumptions.is_empty());
    let guards = p.guards().iter().map(String::as_str).collect::<Vec<_>>();
    assert_eq!(*p, s.check_rewrite(q.left, "y+x", &guards, b)?);
    assert_eq!(
        s.check_rewrite(q.left, "y+x", &["x>2"], b)?.status(),
        Status::Disproved
    );
    Ok(())
}

#[test]
fn unbounded_mistakes_are_not_patched_with_one_sample() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(PAIR, XY, b)?;
    for (g, l, r) in [
        (Goal::Solutions, "x>1", "x>2"),
        (Goal::Strict, "x", "x^2/x"),
        (Goal::Strict, "x/x", "2"),
        (Goal::Strict, "x/x=0", "0=1"),
    ] {
        let r = s.review_step(Query::compare(g, l, r), None, ReviewMode::Repair, b)?;
        assert!(!r.original.accepted() && r.diagnosis.is_some() && r.repair.is_none());
    }
    Ok(())
}

#[test]
fn distinguish_false_justification_from_a_false_claim() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict(PAIR, XY, b)?;
    let q = Query::compare(Goal::Solutions, "x=0", "x^2=0");
    let reason = Reason::Multiply { factor: "x".into() };
    let r = s.review_step(q, Some(&reason), ReviewMode::Repair, b)?;
    assert_eq!(
        r.original.statement().conclusion().status(),
        Status::Certified
    );
    let d = r.diagnosis.ok_or(Error::Invariant("no diagnosis"))?;
    assert_eq!(d.issue, Issue::WrongReason);
    assert_eq!(d.obligation, Some("nonzero_factor"));
    assert_eq!(
        d.witness.ok_or(Error::Invariant("no point"))?.coordinates,
        ["0", "0"]
    );
    let Some(StepRepair::Replacement { change, check, .. }) = r.repair else {
        return Err(Error::Invariant("no correction"));
    };
    assert_eq!(change, Change::ReplaceReason);
    assert!(check.accepted() && !r.original.accepted());
    Ok(())
}

#[test]
fn no_cross_product_of_different_missing_vectors() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict("xy=0", XY, b)?;
    // The correction adds (1,0) and (0,1). A product of the coordinate
    // projections would also admit the unwanted origin.
    let q = Query::compare(Goal::Solutions, "x+y=1", "0=1");
    let r = s.review_step(q, None, ReviewMode::Repair, b)?;
    let Some(StepRepair::Replacement { right, check, .. }) = r.repair else {
        return Err(Error::Invariant("no tuple repair"));
    };
    assert!(check.accepted());
    let origin = Session::default().restrict(r"\begin{cases}x=0\\y=0\end{cases}", XY, b)?;
    assert!(
        origin
            .verify_step(Query::compare(Goal::Solutions, &right, "0=1"), None, b)?
            .accepted()
    );
    let single = origin.review_step(
        Query::compare(Goal::Solutions, "x=y", "0=1"),
        None,
        ReviewMode::Repair,
        b,
    )?;
    let Some(StepRepair::Replacement { check, .. }) = single.repair else {
        return Err(Error::Invariant("missing singleton repair"));
    };
    assert!(check.accepted());
    Ok(())
}

#[test]
fn one_edit_is_withheld_if_a_later_obligation_would_fail() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let s = Session::default().restrict("x+y=1", XY, b)?;
    let step = |from, to: &str| Link::Step {
        from,
        to: to.into(),
        when: None,
        reason: None,
        goal: None,
    };
    let mut c = Chain {
        start: "xy=0".into(),
        steps: vec![step(0, "x=0"), step(1, "y=1")],
        answer: None,
        goal: None,
    };
    let r = s.review_chain(&c, ReviewMode::Repair, b)?;
    assert_eq!(r.diagnosis.and_then(|d| d.node), Some(1));
    assert!(r.repair.is_none());
    c.steps[1] = step(1, r"x=0\lor y=0");
    let r = s.review_chain(&c, ReviewMode::Repair, b)?;
    let repair = r.repair.ok_or(Error::Invariant("no downstream proof"))?;
    assert!(repair.check.accepted());
    assert_eq!(repair.change, Change::AddMissingSolutions);
    assert_eq!(repair.proposed.steps[1], c.steps[1]);
    Ok(())
}

#[test]
fn translated_graphs_with_fourth_roots_fit_the_interactive_budget() -> Result<()> {
    // In coordinates u=x+4 and v=y-4 these are v=u² and u=v².
    // The second component loses both signs of the fourth root of 7.
    let b = &mut Budget::new(Limits::INTERACTIVE);
    let s =
        Session::default()
            .assuming("x>-4", b)?
            .restrict("(-x^2-8x+y-20)(x-y^2+8y-12)=0", XY, b)?;
    let q = Query::compare(
        Goal::Solutions,
        "(x^2+8x+9)/(x+1)=0",
        "((x^2+8x+9)(x-y^2+8y-12))/((x+1)(x-y^2+8y-12))=0",
    );
    let r = s.review_step(q, None, ReviewMode::Repair, b)?;
    let Some(StepRepair::Replacement { change, check, .. }) = r.repair else {
        return Err(Error::Invariant("no algebraic tuple repair"));
    };
    assert_eq!(change, Change::AddMissingSolutions);
    assert!(check.accepted());
    Ok(())
}
