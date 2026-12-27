use rustmath::{
    Chain, Change, Error, Goal, Issue, Link, Query, Reason, Result,
    ReviewMode::{Diagnose, Repair, Validate},
    Session, Status, StepRepair, StepReview,
};

fn review(left: &str, right: &str, goal: Goal) -> Result<StepReview> {
    let s = Session::default();
    s.review_step(
        Query::compare(goal, left, right),
        None,
        Repair,
        &mut s.budget(),
    )
}

fn link(from: usize, to: &str, guard: Option<&str>) -> Link {
    Link::Step {
        from,
        to: to.into(),
        goal: None,
        when: guard.map(str::to_owned),
        reason: None,
    }
}

#[test]
fn keep_the_original_verdict_and_prove_the_correction() -> Result<()> {
    for (a, d, kind) in [
        (r"x\cdot(x-1)=0", "x=1", Change::AddMissingSolutions),
        ("x=1", "x^2=1", Change::RemoveExtraSolutions),
        ("t=-1", "t=1", Change::CorrectSolutions),
        ("x^2=2", "x=1", Change::CorrectSolutions),
        ("x=1", "x^2=2", Change::CorrectSolutions),
        (r"\sqrt{x+2}=x", "x+2=x^2", Change::RestoreSignCondition),
        (
            "|x|=x-2",
            r"x=x-2\lor x=-(x-2)",
            Change::RestoreSignCondition,
        ),
    ] {
        let r = review(a, d, Goal::Solutions)?;
        assert!(!r.original.accepted());
        assert_eq!(
            r.original.statement().conclusion().status,
            Status::Disproved
        );
        assert!(r.diagnosis.is_some_and(|e| e.witness.is_some()));
        let Some(StepRepair::Replacement {
            change,
            right,
            reason,
            check,
        }) = r.repair
        else {
            return Err(Error::Invariant("missing correction"));
        };
        assert_eq!(kind, change, "{a} => {d}");
        assert!(check.accepted());
        assert_eq!(check.statement().statement().goal, Goal::Solutions);
        let s = Session::default();
        let same = s.review_step(
            Query::compare(Goal::Solutions, a, &right),
            Some(&reason),
            Repair,
            &mut s.budget(),
        )?;
        assert!(same.original.accepted() && same.repair.is_none() && same.diagnosis.is_none());
    }
    Ok(())
}

#[test]
fn guards_restore_holes_but_cannot_cover_up_wrong_values() -> Result<()> {
    let r = review(r"\frac{x^2-1}{x-1}", "x+1", Goal::Strict)?;
    assert_eq!(r.diagnosis.map(|i| i.issue), Some(Issue::ExtendedDomain));
    let Some(StepRepair::Guarded(p)) = r.repair else {
        return Err(Error::Invariant("missing restriction"));
    };
    assert_eq!(p.status(), Status::Certified);
    assert_eq!(p.value(), Some("x + 1"));
    assert!(!p.guards().is_empty());
    assert_eq!(
        p.domain_check().statement().assumptions,
        Vec::<String>::new()
    );
    for (a, d) in [
        (r"\frac{x}{x}", "2"),
        ("x", r"\frac{x^2}{x}"),
        ("x+1", "x-1"),
    ] {
        assert!(review(a, d, Goal::Strict)?.repair.is_none());
    }
    assert!(review("x>0", "x>1", Goal::Solutions)?.repair.is_none());
    Ok(())
}

#[test]
fn rejected_justification_is_never_relabelled_in_place() -> Result<()> {
    let s = Session::default();
    let q = Query::compare(Goal::Solutions, "x=0", "x^2=0");
    let r = Reason::Multiply { factor: "x".into() };
    for mode in [Validate, Diagnose, Repair] {
        let audit = s.review_step(q, Some(&r), mode, &mut s.budget())?;
        assert_eq!(
            audit.original.statement().conclusion().status,
            Status::Certified
        );
        assert!(!audit.original.accepted());
        assert_eq!(audit.diagnosis.is_some(), mode != Validate);
        if let Some(d) = audit.diagnosis {
            assert_eq!(d.issue, Issue::WrongReason);
            assert_eq!(d.obligation, Some("nonzero_factor"));
            assert!(d.witness.is_some());
        }
        assert_eq!(audit.repair.is_some(), mode == Repair);
        if let Some(StepRepair::Replacement { change, check, .. }) = audit.repair {
            assert_eq!(change, Change::ReplaceReason);
            assert!(check.accepted());
        }
    }
    Ok(())
}

#[test]
fn replay_the_dependents_before_returning_a_graph_change() -> Result<()> {
    let s = Session::default();
    let mut chain = Chain {
        start: r"x\cdot(x-1)=0".into(),
        steps: vec![link(0, "x=1", None)],
        goal: None,
        answer: None,
    };
    let fixed = s.review_chain(&chain, Repair, &mut s.budget())?;
    let repair = fixed.repair.ok_or(Error::Invariant("missing repair"))?;
    assert!(repair.check.accepted());
    assert_eq!(repair.proposed.start, chain.start);
    assert_eq!(repair.proposed.goal, chain.goal);
    assert_eq!(fixed.diagnosis.and_then(|d| d.node), Some(1));
    chain.steps.push(link(1, "2x=2", None));
    let rejected = s.review_chain(&chain, Repair, &mut s.budget())?;
    assert!(rejected.repair.is_none());
    chain.steps[1] = link(1, r"x=1\lor x=0", None);
    let ok = s.review_chain(&chain, Repair, &mut s.budget())?;
    assert!(ok.repair.is_some_and(|r| r.check.accepted()));
    Ok(())
}

#[test]
fn restore_a_missing_case_and_a_misreported_answer() -> Result<()> {
    let s = Session::default();
    let mut chain = Chain {
        start: "x^2=1".into(),
        steps: vec![link(0, "x=1", Some("x>0"))],
        goal: None,
        answer: None,
    };
    let result = s.review_chain(&chain, Repair, &mut s.budget())?;
    assert_eq!(result.diagnosis.map(|d| d.issue), Some(Issue::MissingCase));
    let repair = result.repair.ok_or(Error::Invariant("missing branch"))?;
    assert!(repair.check.accepted());
    assert_eq!(repair.proposed.steps.len(), 2);
    chain = repair.proposed;
    chain.answer = Some("x=1".into());
    let corrected = s.review_chain(&chain, Repair, &mut s.budget())?;
    assert_eq!(
        corrected.diagnosis.map(|d| d.issue),
        Some(Issue::UnjustifiedAnswer)
    );
    assert!(
        corrected
            .repair
            .is_some_and(|p| p.change == Change::AssembleAnswer && p.check.accepted())
    );
    Ok(())
}

#[test]
fn respect_assumptions_and_the_direction_of_implication() -> Result<()> {
    let s = Session::default();
    let q = Query::compare(Goal::Solutions, r"x\cdot(x-1)=0", "x=1");
    let local = s.assuming(r"x\ne0", &mut s.budget())?;
    let audit = local.review_step(q, None, Repair, &mut local.budget())?;
    assert!(audit.original.accepted() && audit.repair.is_none());
    let inconsistent = local.assuming("x=0", &mut local.budget())?;
    let audit = inconsistent.review_step(q, None, Repair, &mut inconsistent.budget())?;
    assert_eq!(audit.diagnosis.map(|d| d.issue), Some(Issue::Unresolved));
    assert!(audit.repair.is_none());
    let forward = review("x^2=1", "x=1", Goal::Implies)?;
    let Some(StepRepair::Replacement { check, .. }) = forward.repair else {
        return Err(Error::Invariant("missing directed repair"));
    };
    assert_eq!(check.statement().statement().goal, Goal::Implies);
    Ok(())
}
