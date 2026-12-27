use rustmath::{Computation, Interpretation, Profile, Result, Session, Status};

fn session() -> Session {
    Session::new(Interpretation::Programmable, Profile::Interactive)
}

#[test]
fn placeholder_equality_and_explicit_rules_are_structural() -> Result<()> {
    let s = session();
    let b = &mut s.budget();
    for expression in [
        r"\operatorname{replace}(x-x,\square_u-\square_u,0)",
        r"\operatorname{replace}(x-x,\operatorname{rule}(\square_u-\square_u,0))",
    ] {
        let edit = s.expand(expression, b)?;
        assert_eq!(edit.rewrites, 1);
        assert!(edit.expression.structural_eq(&s.parse("0", b)?, b)?);
    }
    let edit = s.expand(r"\operatorname{replace}(x-y,\square_u-\square_u,0)", b)?;
    assert_eq!(edit.rewrites, 0);
    assert!(edit.expression.structural_eq(&s.parse("x-y", b)?, b)?);
    let once = s.expand(r"\operatorname{replace}(x+x,\square_u,\square_u+1)", b)?;
    assert_eq!(once.rewrites, 1);
    assert!(once.expression.structural_eq(&s.parse("(x+x)+1", b)?, b)?);
    Ok(())
}

#[test]
fn every_rewrite_keeps_the_original_domain_and_the_new_restrictions() -> Result<()> {
    let s = session();
    for p in 1..=9 {
        for q in 1..=9 {
            let b = &mut s.budget();
            let from = format!(r"\frac{{x-{p}}}{{x-{p}}}");
            let value = format!(r"\frac{{1}}{{x-{q}}}");
            let program = format!(r"\operatorname{{replace}}({from},\square_u/\square_u,{value})");
            let expected = format!(r"({from})\cdot ({value})");
            let check = s.check_equivalence(&program, &expected, b)?;
            assert_eq!(check.conclusion().status, Status::Certified, "{p} {q}");
        }
    }
    let b = &mut s.budget();
    let raw = r"\operatorname{replace}(x/x,\square_u/\square_u,1)";
    let e = s.evaluate(raw, b)?;
    let Computation::Scalar(result) = e.result else {
        return Err(rustmath::Error::Invariant("expected checked scalar"));
    };
    assert_eq!(result.guards(), [r"x \ne 0"]);
    let narrowed = r"\operatorname{replace}(1,1,1/x)";
    assert_eq!(
        s.check_equivalence(narrowed, "1", b)?.conclusion().status,
        Status::Disproved
    );
    Ok(())
}

#[test]
fn reject_ambiguous_template_scope_and_undeclared_names() {
    let s = session();
    for input in [
        r"\operatorname{replace}(1,2,\square_u)",
        r"\operatorname{replace}(x,x,y\mapsto x)",
        r"\operatorname{replace}(x,x,\operatorname{let}(y,1,x))",
        r"\operatorname{replace}(x\mapsto x,x,1)",
        r"\operatorname{replace}(x,\square_u,\square_v)",
        r"\operatorname{rule}(x,x)",
        r"\square_u",
    ] {
        assert!(s.expand(input, &mut s.budget()).is_err(), "{input}");
    }
}
