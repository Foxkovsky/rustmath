use rustmath::{Chain, ChainIssue, Error, Goal, Link, LinkCheck, Reason, Result, Session, Status};

fn step(from: usize, to: &str) -> Link {
    Link::Step {
        from,
        to: to.into(),
        goal: None,
        when: None,
        reason: None,
    }
}
fn branch(from: usize, guard: &str, to: &str) -> Link {
    Link::Step {
        from,
        to: to.into(),
        goal: None,
        when: Some(guard.into()),
        reason: None,
    }
}
fn derive(start: &str, steps: Vec<Link>) -> Chain {
    Chain {
        start: start.into(),
        steps,
        answer: None,
        goal: None,
    }
}

#[test]
fn check_each_branch_under_its_own_scope_then_join() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let mut chain = derive(
        "x^2=x",
        vec![
            branch(0, "x=0", "0=0"),
            Link::Step {
                from: 0,
                to: "x=1".into(),
                goal: None,
                when: Some(r"x\ne 0".into()),
                reason: Some(Reason::Divide {
                    divisor: "x".into(),
                }),
            },
            step(2, "2x=2"),
        ],
    );
    chain.answer = Some(r"x=0\lor x=1".into());
    let r = s.verify_chain(&chain, &mut b)?;
    assert!(r.accepted(), "{:?}", r.issue());
    assert_eq!(r.links().len(), 3);
    assert_eq!(r.cases().len(), 1);
    assert_eq!(r.cases()[0].coverage.conclusion().status, Status::Certified);
    assert_eq!(
        r.endpoint().conclusion().solutions.as_deref(),
        Some(r"\{0,1\}")
    );
    assert!(
        r.assembly()
            .is_some_and(|x| x.conclusion().status == Status::Certified)
    );
    assert!(s.context().assumptions().is_empty());
    chain.answer = Some("x=1".into());
    let r = s.verify_chain(&chain, &mut b)?;
    assert_eq!(r.issue(), Some(ChainIssue::UnjustifiedAnswer {}));
    assert_eq!(r.endpoint().conclusion().lost.as_deref(), Some(r"\{0\}"));
    Ok(())
}

#[test]
fn undefined_condition_and_its_negation_can_miss_a_real_solution() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let chain = derive(
        "x=x",
        vec![
            branch(0, r"\frac{1}{x}>0", "1=1"),
            branch(0, r"\neg(\frac{1}{x}>0)", "0=0"),
        ],
    );
    let r = s.verify_chain(&chain, &mut b)?;
    assert_eq!(r.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
    assert!(r.links().iter().all(LinkCheck::accepted));
    let lost = &r.cases()[0].coverage.conclusion().counterexample;
    assert_eq!(lost.as_ref().map(|w| w.point.as_str()), Some("0"));
    assert_eq!(r.endpoint().conclusion().lost.as_deref(), Some(r"\{0\}"));
    Ok(())
}

#[test]
fn a_discarded_branch_needs_a_proof_of_impossibility() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let mut chain = derive(
        "x=1",
        vec![
            Link::Exclude {
                from: 0,
                when: "x<0".into(),
            },
            branch(0, r"x\ge 0", "x=1"),
        ],
    );
    assert!(s.verify_chain(&chain, &mut b)?.accepted());
    chain.start = "x^2=1".into();
    let report = s.verify_chain(&chain, &mut b)?;
    assert_eq!(report.issue(), Some(ChainIssue::InvalidLink { node: 1 }));
    assert!(report.links()[1].accepted());
    assert_eq!(
        report.endpoint().conclusion().lost.as_deref(),
        Some(r"\{-1\}")
    );
    Ok(())
}

#[test]
fn forward_steps_are_local_proofs_until_the_reverse_is_closed() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let mut chain = derive(
        r"\sqrt{x+2}=x",
        vec![
            Link::Step {
                from: 0,
                to: "x+2=x^2".into(),
                goal: Some(Goal::Implies),
                when: None,
                reason: Some(Reason::Square {}),
            },
            step(1, r"x=-1\lor x=2"),
        ],
    );
    let r = s.verify_chain(&chain, &mut b)?;
    assert_eq!(r.issue(), Some(ChainIssue::IncompleteDerivation {}));
    assert!(r.links().iter().all(LinkCheck::accepted));
    assert_eq!(r.endpoint().conclusion().extra.as_deref(), Some(r"\{-1\}"));
    chain.steps.push(Link::Filter {
        from: 2,
        to: "x=2".into(),
    });
    assert!(s.verify_chain(&chain, &mut b)?.accepted());
    for candidate in ["x=-1", "x=7", "0=1"] {
        chain.steps[2] = Link::Filter {
            from: 2,
            to: candidate.into(),
        };
        let r = s.verify_chain(&chain, &mut b)?;
        assert_eq!(r.issue(), Some(ChainIssue::InvalidLink { node: 3 }));
        assert_eq!(r.endpoint().conclusion().status, Status::Disproved);
    }
    Ok(())
}

#[test]
fn a_correct_final_answer_cannot_overwrite_a_broken_derivation() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let mut chain = derive("x^2=x", vec![step(0, "x=1"), step(1, r"x=1\lor x=0")]);
    let broken = s.verify_chain(&chain, &mut b)?;
    assert_eq!(broken.endpoint().conclusion().status, Status::Certified);
    assert_eq!(broken.issue(), Some(ChainIssue::InvalidLink { node: 1 }));
    assert_eq!(broken.links()[1], LinkCheck::Blocked { ancestor: 1 });
    chain.steps[0] = step(0, r"x\cdot(x-1)=0");
    assert!(s.verify_chain(&chain, &mut b)?.accepted());
    chain.steps[0] = step(0, "x=0");
    let reverted = s.verify_chain(&chain, &mut b)?;
    assert_eq!(reverted.issue(), broken.issue());
    assert_ne!(reverted.links()[0], broken.links()[0]);
    Ok(())
}

#[test]
fn strict_scalar_equality_never_uses_common_domain_as_an_edge() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let mut chain = derive(r"\frac{x^2-1}{x-1}", vec![step(0, "x+1")]);
    assert!(!s.verify_chain(&chain, &mut b)?.accepted());
    let guarded = s.assuming(r"x\ne 1", &mut b)?;
    assert!(guarded.verify_chain(&chain, &mut b)?.accepted());
    chain.goal = Some(Goal::Common);
    assert!(matches!(
        s.verify_chain(&chain, &mut b),
        Err(Error::Invalid(_))
    ));
    Ok(())
}

#[test]
fn malformed_dependencies_and_scope_changes_are_rejected() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    for links in [
        vec![],
        vec![step(1, "x=1")],
        vec![step(3, "x=1")],
        vec![step(0, "x=1"), step(0, "x=1")],
        vec![Link::Filter {
            from: 0,
            to: "x=1".into(),
        }],
        vec![
            Link::Exclude {
                from: 0,
                when: "x<0".into(),
            },
            step(1, "x=2"),
        ],
        vec![step(0, "x")],
    ] {
        assert!(matches!(
            s.verify_chain(&derive("x=1", links), &mut b),
            Err(Error::Invalid(_))
        ));
    }
    assert!(
        s.verify_chain(&derive("x=x", vec![step(0, "0=0"), step(1, "y=y")]), &mut b)
            .is_err()
    );
    Ok(())
}

#[test]
fn single_and_nested_guards_apply_to_terminals() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let partial = derive("x^2=1", vec![branch(0, "x>0", "x=1")]);
    let r = s.verify_chain(&partial, &mut b)?;
    assert_eq!(r.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
    assert_eq!(r.endpoint().conclusion().lost.as_deref(), Some(r"\{-1\}"));
    let nested = derive(
        "x^2=1",
        vec![
            branch(0, "x>0", "x=1"),
            branch(0, "x<0", "x=-1"),
            branch(1, r"x\ne 0", r"(x-1)\cdot(x+2)=0"),
        ],
    );
    let r = s.verify_chain(&nested, &mut b)?;
    assert!(r.accepted());
    assert_eq!(
        r.endpoint().conclusion().right_solutions.as_deref(),
        Some(r"\{-1,1\}")
    );
    Ok(())
}

#[test]
fn false_and_undefined_are_distinct_in_a_strict_derivation() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    let mut chain = derive(r"\frac{x}{x}=1", vec![step(0, r"x\ne 0")]);
    assert!(s.verify_chain(&chain, &mut b)?.accepted());
    chain.goal = Some(Goal::Strict);
    let r = s.verify_chain(&chain, &mut b)?;
    assert_eq!(r.issue(), Some(ChainIssue::InvalidLink { node: 1 }));
    assert_eq!(r.endpoint().conclusion().status, Status::Disproved);
    Ok(())
}
