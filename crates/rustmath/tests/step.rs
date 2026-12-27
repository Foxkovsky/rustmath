use rustmath::{Goal, Query, Reason, ReasonStatus, Result, Session, Status};

#[test]
fn a_true_proposition_and_an_invalid_reason_are_distinct() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let q = Query::compare(Goal::Solutions, "x=0", "x^2=0");
    let reason = Reason::Multiply { factor: "x".into() };
    let report = s.verify_step(q, Some(&reason), &mut b)?;
    assert_eq!(report.statement().conclusion().status, Status::Certified);
    assert_eq!(report.reason(), ReasonStatus::UnmetCondition);
    assert!(!report.accepted());
    let first = &report.obligations()[0];
    assert_eq!(first.kind, "nonzero_factor");
    assert_eq!(
        first
            .proof
            .conclusion()
            .counterexample
            .as_ref()
            .map(|w| w.point.as_str()),
        Some("0")
    );
    let forward = Query {
        goal: Goal::Implies,
        ..q
    };
    assert!(s.verify_step(forward, Some(&reason), &mut b)?.accepted());
    let truth = s.verify_step(q, None, &mut b)?;
    assert_eq!(truth.reason(), ReasonStatus::NotClaimed);
    assert!(truth.accepted());
    Ok(())
}

#[test]
fn operation_must_match_each_side_and_direction() -> Result<()> {
    use Reason::*;
    let s = Session::default();
    let mut b = s.budget();
    for (from, to, rule) in [
        (
            "x<1",
            "-x>-1",
            Multiply {
                factor: "-1".into(),
            },
        ),
        (
            "-2x<6",
            "x>-3",
            Divide {
                divisor: "-2".into(),
            },
        ),
        ("x+5=2", "x=-3", Add { term: "-5".into() }),
        ("x+1=2", "2=x+1", Swap {}),
        ("x<1", "1>x", Swap {}),
        ("x=1", "x=1", Identity {}),
        ("x=1", "x^3=1", SignTable {}),
        (r"\sqrt{x+2}=x", r"x+2=x^2\land x\ge 0", RemoveSqrt {}),
        (r"|x|=2", r"(x=2\lor x=-2)\land 2\ge 0", RemoveAbs {}),
    ] {
        let q = Query::compare(Goal::Solutions, from, to);
        let audit = s.verify_step(q, Some(&rule), &mut b)?;
        assert!(audit.accepted(), "{from} {to} {:?}", audit.reason());
        assert_eq!(audit.reason(), ReasonStatus::Accepted);
    }
    for (from, to, rule) in [
        ("x<1", "-x>-1", Swap {}),
        ("x+5=2", "x=-3", Add { term: "2".into() }),
        ("x=1", "2x=2", Multiply { factor: "3".into() }),
        ("x+1=2", "x=1", Identity {}),
        (r"\sqrt{x+2}=x", "x=2", RemoveSqrt {}),
        ("|x|=1", "x^2=1", RemoveAbs {}),
    ] {
        let audit = s.verify_step(
            Query::compare(Goal::Solutions, from, to),
            Some(&rule),
            &mut b,
        )?;
        assert_eq!(audit.statement().conclusion().status, Status::Certified);
        assert_eq!(audit.reason(), ReasonStatus::WrongForm, "{from}");
        assert!(!audit.accepted());
    }
    Ok(())
}

#[test]
fn conditional_operations_require_the_whole_source_domain() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let q = Query::compare(Goal::Solutions, "x=1", r"x+\frac{1}{x}=1+\frac{1}{x}");
    let rule = Reason::Add {
        term: r"\frac{1}{x}".into(),
    };
    let audit = s.verify_step(q, Some(&rule), &mut b)?;
    assert_eq!(audit.statement().conclusion().status, Status::Certified);
    assert_eq!(audit.reason(), ReasonStatus::UnmetCondition);
    let branch = s.assuming(r"x\ne 0", &mut b)?;
    assert!(branch.verify_step(q, Some(&rule), &mut b)?.accepted());
    let branch = s.assuming("x<0", &mut b)?;
    let q = Query::compare(Goal::Solutions, "x<-1", "x^2>1");
    assert!(
        branch
            .verify_step(q, Some(&Reason::Square {}), &mut b)?
            .accepted()
    );
    let q = Query::compare(Goal::Solutions, "x<1", "x^2>x");
    assert!(
        branch
            .verify_step(q, Some(&Reason::Multiply { factor: "x".into() }), &mut b)?
            .accepted()
    );
    Ok(())
}

#[test]
fn squaring_requires_a_reverse_check_until_candidates_are_filtered() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let q = Query::compare(Goal::Implies, r"\sqrt{x+2}=x", "x+2=x^2");
    let rule = Reason::Square {};
    let forward = s.verify_step(q, Some(&rule), &mut b)?;
    assert!(forward.accepted());
    assert!(forward.needs_reverse_check());
    assert_eq!(
        forward.statement().conclusion().extra.as_deref(),
        Some(r"\{-1\}")
    );
    let both = Query {
        goal: Goal::Solutions,
        ..q
    };
    let wrong = s.verify_step(both, Some(&rule), &mut b)?;
    assert_eq!(wrong.reason(), ReasonStatus::UnmetCondition);
    assert_eq!(wrong.statement().conclusion().status, Status::Disproved);
    let guarded = s.assuming(r"x\ge 0", &mut b)?;
    let fixed = guarded.verify_step(both, Some(&rule), &mut b)?;
    assert!(fixed.accepted());
    assert!(!fixed.needs_reverse_check());
    Ok(())
}

#[test]
fn simplification_preserves_each_side_even_when_equations_are_equivalent() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    for (before, after, ok) in [
        ("2(x+3)=6", "2x+6=6", true),
        ("x=2", "2x=4", false),
        (r"\frac{x}{x}=0", "1=0", false),
        ("x<1", "1>x", false),
    ] {
        let q = Query::compare(Goal::Solutions, before, after);
        let step = s.verify_step(q, Some(&Reason::Simplify {}), &mut b)?;
        assert_eq!(step.statement().conclusion().status, Status::Certified);
        assert_eq!(step.accepted(), ok, "{before} => {after}");
        if ok {
            assert_eq!(step.obligations().len(), 2);
        }
    }
    Ok(())
}
