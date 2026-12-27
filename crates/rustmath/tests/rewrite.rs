use rustmath::{Goal, Query, Result, Session, Status};

#[test]
fn simplification_preserves_every_hole_and_replays_both_obligations() -> Result<()> {
    let s = Session::default();
    for (input, value, domain) in [
        (
            r"\frac{x^2-1}{x-1}",
            "x + 1",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (
            r"\frac{1}{\frac{1}{x}}",
            "x",
            r"(-\infty,0) \cup (0,\infty)",
        ),
        ("x^0", "1", r"(-\infty,0) \cup (0,\infty)"),
        (r"\frac{x}{x}", "1", r"(-\infty,0) \cup (0,\infty)"),
        (
            r"\frac{0}{x^2-1}",
            "0",
            r"(-\infty,-1) \cup (-1,1) \cup (1,\infty)",
        ),
        (r"\frac{1}{2}+\frac{1}{3}", r"\frac{5}{6}", r"\mathbb{R}"),
    ] {
        let mut b = s.budget();
        let result = s.simplify(input, &mut b)?;
        assert_eq!(result.status(), Status::Certified);
        assert_eq!(result.value(), Some(value), "{input}");
        assert_eq!(result.domain(), domain);
        let guards = result
            .guards()
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>();
        let fresh = s.check_rewrite(input, value, &guards, &mut b)?;
        assert_eq!(result, fresh);
        for checked in [Some(result.domain_check()), result.equality_check()]
            .into_iter()
            .flatten()
        {
            let statement = checked.statement();
            let mut branch = s.clone();
            for assumption in &statement.assumptions {
                branch = branch.assuming(assumption, &mut b)?;
            }
            let q = Query {
                goal: statement.goal,
                left: &statement.left,
                right: statement.right.as_deref(),
            };
            let json = checked.export(&mut b)?;
            assert_eq!(branch.verify_certificate(q, &json, &mut b)?, *checked);
        }
    }
    Ok(())
}

#[test]
fn adding_a_convenient_hypothesis_cannot_justify_a_rewrite() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    for (input, value, guards) in [
        (r"\frac{x}{x}", "1", vec![]),
        ("x", "0", vec!["x=0"]),
        ("x", "x", vec!["x>0"]),
        ("x", "x", vec!["0=1"]),
    ] {
        let bad = s.check_rewrite(input, value, &guards, &mut b)?;
        assert_eq!(bad.domain_check().statement().goal, Goal::Solutions);
        assert_eq!(bad.status(), Status::Disproved);
        assert!(bad.value().is_none());
        assert!(bad.equality_check().is_none());
    }
    let wrong = s.check_rewrite(r"\frac{x}{x}", "2", &[r"x\ne 0"], &mut b)?;
    assert_eq!(wrong.status(), Status::Disproved);
    assert_eq!(wrong.domain_check().conclusion().status, Status::Certified);
    assert!(wrong.value().is_none());
    Ok(())
}

#[test]
fn a_placeholder_value_never_escapes_for_undefined_arithmetic() -> Result<()> {
    let s = Session::default();
    let mut b = s.budget();
    for input in [r"\frac{1}{0}", "0^0", r"\frac{x}{x-x}"] {
        let out = s.simplify(input, &mut b)?;
        assert_eq!(out.status(), Status::Certified);
        assert_eq!(out.domain(), r"\varnothing");
        assert_eq!(out.value(), None);
    }
    let empty = s.assuming("0=1", &mut b)?.simplify("x", &mut b)?;
    assert_eq!(empty.status(), Status::Unknown);
    assert!(empty.value().is_none());
    Ok(())
}

#[test]
fn generated_results_replay_from_their_published_latex() -> rustmath::Result<()> {
    use rustmath::{Query, Session};
    let s = Session::default();
    for input in [
        "x+x",
        "5x-2x+7",
        r"\frac{x^3+x^2}{x}",
        r"\frac{2x^3-6x+1}{3x^2-1}",
    ] {
        let mut b = s.budget();
        let checked = s.simplify(input, &mut b)?;
        for proof in std::iter::once(checked.domain_check()).chain(checked.equality_check()) {
            let claim = proof.statement();
            let mut context = s.for_variable(&claim.variable, &mut b)?;
            for assumption in &claim.assumptions {
                context = context.assuming(assumption, &mut b)?;
            }
            let q = Query {
                goal: claim.goal,
                left: &claim.left,
                right: claim.right.as_deref(),
            };
            let replay = context.verify_certificate(q, &proof.export(&mut b)?, &mut b)?;
            assert_eq!(replay, *proof);
        }
    }
    Ok(())
}
