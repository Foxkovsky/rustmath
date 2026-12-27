use rustmath::{
    Budget, Error, Goal, Interpretation, Limits, Profile, Query, Resource, Result, Session, Status,
    Timing::{Captured, Delayed},
    latex,
};

fn session() -> Session {
    Session::new(Interpretation::Programmable, Profile::Interactive)
}

fn expands(s: &Session, program: &str, expected: &str) -> Result<()> {
    let b = &mut s.budget();
    let value = s.expand(program, b)?.expression;
    let text = latex(&value, b)?;
    assert!(
        s.parse(&text, b)?.structural_eq(&value, b)?,
        "round-trip {text}"
    );
    assert!(
        s.parse(expected, b)?.structural_eq(&value, b)?,
        "{program} expanded to {text}"
    );
    Ok(())
}

#[test]
fn lexical_definitions_freeze_only_the_transitive_environment() -> Result<()> {
    let b = &mut session().budget();
    let old = session()
        .define("a", "2", Captured, b)?
        .define("f(t)", r"a\cdot t", Delayed, b)?
        .define("g(x)", "f(x)+a", Captured, b)?;
    let new = old.define("a", "3", Captured, b)?;
    assert_eq!(old.simplify("f(5)", b)?.value(), Some("10"));
    assert_eq!(new.simplify("f(5)", b)?.value(), Some("15"));
    assert_eq!(new.simplify("g(5)", b)?.value(), Some("12"));
    assert_eq!(new.expand("g(1)", b)?.bindings, ["a", "f", "g"]);
    let fork = new.define("f(x)", "f(x)+1", Captured, b)?;
    assert_eq!(fork.simplify("f(5)", b)?.value(), Some("16"));
    assert_eq!(new.simplify("f(5)", b)?.value(), Some("15"));
    Ok(())
}

#[test]
fn never_capture_a_callers_local_by_name() -> Result<()> {
    let b = &mut session().budget();
    let s = session()
        .define("d", "y", Delayed, b)?
        .define("h(x,y)", "x-y", Captured, b)?;
    expands(&s, r"\operatorname{apply}(y\mapsto d,1)", "y")?;
    expands(&s, "h(y,x)", "y-x")?;
    expands(&s, r"\operatorname{let}(x,x,x\mapsto x)", r"v_1\mapsto v_1")?;
    expands(
        &s,
        r"\operatorname{apply}(x\mapsto y\mapsto x,y)",
        r"v_1\mapsto y",
    )?;
    expands(
        &s,
        r"\operatorname{apply}(x\mapsto y\mapsto x,v_1)",
        r"v_2\mapsto v_1",
    )?;
    expands(
        &s,
        r"\operatorname{apply}(\operatorname{let}(x,y,y\mapsto x+y),3)",
        "y+3",
    )?;
    expands(
        &s,
        r"\operatorname{let}(x,1,x)+\operatorname{let}(x,2,x)",
        "1+2",
    )?;
    Ok(())
}

#[test]
fn higher_order_functions_map_and_compose_right_to_left() -> Result<()> {
    let b = &mut session().budget();
    let s = session()
        .define("f(x)", "x+1", Captured, b)?
        .define("g(x)", "x^2", Delayed, b)?
        .define("h(u,x)", "u(u(x))", Delayed, b)?;
    assert_eq!(s.simplify("h(f,4)", b)?.value(), Some("6"));
    assert_eq!(
        s.simplify(r"\operatorname{apply}(\operatorname{compose}(g,f),4)", b)?
            .value(),
        Some("25")
    );
    expands(
        &s,
        r"\operatorname{map}(f,\operatorname{list}(1,2,x))",
        r"\operatorname{list}(1+1,2+1,x+1)",
    )?;
    expands(
        &s,
        r"\operatorname{map}(x\mapsto x^2,\operatorname{list}(1,x))",
        r"\operatorname{list}(1^2,x^2)",
    )?;
    Ok(())
}

#[test]
fn strict_arguments_survive_unused_parameters_and_closures() -> Result<()> {
    let b = &mut session().budget();
    let s = session().define("g(t)", "1", Captured, b)?;
    for value in [
        r"g(\frac{1}{x})",
        r"g(g(\frac{1}{x}))",
        r"\operatorname{let}(a,\frac1x,1)",
        r"g(\operatorname{list}(1,\frac{1}{x}))",
        r"\operatorname{apply}(\operatorname{let}(a,\frac1x,t\mapsto 1),2)",
    ] {
        let q = s.check_equivalence(value, r"\frac{x}{x}", b)?;
        assert_eq!(q.conclusion().status, Status::Certified, "{value}");
        let d = s.differentiate(value, b)?;
        assert_eq!(d.value(), Some("0"));
        assert_eq!(d.guards(), [r"x \ne 0"]);
    }
    let valid = s.check_equivalence(r"g(\sqrt{x})", r"\operatorname{require}(1,\sqrt{x})", b)?;
    assert_eq!(valid.conclusion().status, Status::Certified);
    expands(&s, r"g(t\mapsto\frac1x)", "1")?;
    Ok(())
}

#[test]
fn closures_preserve_free_names_even_after_a_later_global_definition() -> Result<()> {
    let mut b = session().budget();
    let s = session()
        .define("f(t)", "a+t", Captured, &mut b)?
        .define("a", "5", Captured, &mut b)?;
    let q = s.solve("f(1)=3", &mut b)?;
    assert_eq!(q.statement().left, "a + 1 = 3");
    assert_eq!(q.conclusion().solutions.as_deref(), Some(r"\{2\}"));
    let proof = q.export(&mut b)?;
    assert!(
        s.verify_certificate(Query::solve("f(1)=3"), &proof, &mut b)
            .is_err()
    );
    let check = s.verify_certificate(Query::solve(&q.statement().left), &proof, &mut b)?;
    assert_eq!(q, check);
    Ok(())
}

#[test]
fn branch_selection_is_exact_lazy_and_bounded() -> Result<()> {
    let mut b = session().budget();
    let s = session().define(
        "f(n)",
        r"\operatorname{if}(n=0,1,n\cdot f(n-1))",
        Delayed,
        &mut b,
    )?;
    assert_eq!(s.simplify("f(6)", &mut b)?.value(), Some("720"));
    expands(
        &s,
        r"\operatorname{if}(\frac{1}{3}<\frac{1}{2},1,f(-1))",
        "1",
    )?;
    assert!(s.expand("f(x)", &mut b).is_err());
    assert!(
        s.expand(r"\operatorname{if}(\frac{1}{0}=0,1,2)", &mut b)
            .is_err()
    );
    let cycle = session()
        .define("x", "y", Delayed, &mut b)?
        .define("y", "x", Delayed, &mut b)?;
    let mut small = Budget::new(Limits {
        depth: 20,
        ..Limits::default()
    });
    assert!(matches!(
        cycle.expand("x", &mut small),
        Err(Error::Resource(Resource::Depth))
    ));
    Ok(())
}

#[test]
fn definitions_do_not_change_school_interpretation_or_target() -> Result<()> {
    let b = &mut session().budget();
    assert!(Session::default().define("x", "2", Captured, b).is_err());
    for name in ["f(x,x)", "x+1", "f(x+1)", "2", r"\sin(x)"] {
        assert!(session().define(name, "2", Captured, b).is_err(), "{name}");
    }
    assert!(
        session()
            .for_variable("x", b)?
            .define("x", "2", Delayed, b)
            .is_err()
    );
    assert!(
        session()
            .define("x", "2", Delayed, b)?
            .for_variable("x", b)
            .is_err()
    );
    let s = session().define("f(t)", "t", Captured, b)?;
    assert!(s.expand("f(1,2)", b).is_err());
    let p = s.assuming("f(x)>0", b)?.define("f(t)", "-t", Delayed, b)?;
    let result = p.run(Query::compare(Goal::Strict, "f(x)", "-x"), b)?;
    assert_eq!(result.statement().assumptions, ["x > 0"]);
    assert_eq!(result.conclusion().status, Status::Certified);
    Ok(())
}
