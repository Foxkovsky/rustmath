use rustmath::{
    Budget, Error, Interpretation, Limits, Profile, Resource, Result, Session, Timing, latex,
};

fn program() -> Result<Session> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    s.define("f(x)", "x+1", Timing::Delayed, &mut s.budget())
}

#[test]
fn function_previews_never_turn_into_scalar_claims() -> Result<()> {
    let s = program()?;
    let b = &mut s.budget();
    for expr in [
        "f",
        r"x\mapsto x",
        r"\operatorname{list}(1,\operatorname{list}(f))",
    ] {
        assert!(s.expand(expr, b)?.contains_function);
        assert!(s.check_equivalence(expr, expr, b).is_err());
    }
    assert!(
        s.assuming("x>0", b)?
            .define("x", "2", Timing::Captured, b)
            .is_err()
    );
    assert!(s.solve("f=1", b).is_err());
    Ok(())
}

#[test]
fn wide_list_charges_cached_references_at_exact_budget_boundaries() -> Result<()> {
    let s = program()?;
    let program = format!(r"\operatorname{{list}}({})", ["f(7)"; 160].join(","));
    let mut b = s.budget();
    s.expand(&program, &mut b)?;
    let u = b.usage();
    let exact = Limits {
        bytes: u.bytes,
        nodes: u.nodes,
        operations: u.operations,
        depth: u.max_depth,
        ..Limits::default()
    };
    s.expand(&program, &mut Budget::new(exact))?;
    for (limits, expected) in [
        (
            Limits {
                bytes: u.bytes - 1,
                ..exact
            },
            Resource::Memory,
        ),
        (
            Limits {
                nodes: u.nodes - 1,
                ..exact
            },
            Resource::Nodes,
        ),
        (
            Limits {
                depth: u.max_depth - 1,
                ..exact
            },
            Resource::Depth,
        ),
        (
            Limits {
                operations: u.operations - 1,
                ..exact
            },
            Resource::Operations,
        ),
    ] {
        let mut restricted = Budget::new(limits);
        assert_eq!(
            s.expand(&program, &mut restricted).err(),
            Some(Error::Resource(expected))
        );
        assert_eq!(restricted.check(), Err(expected));
    }
    Ok(())
}

#[test]
fn exponential_output_is_limited_even_with_shared_terms() -> Result<()> {
    let s = program()?.define("d(x)", "x+x", Timing::Captured, &mut Budget::default())?;
    let input = format!("{}x{}", "d(".repeat(18), ")".repeat(18));
    let mut b = Budget::new(Limits {
        output_bytes: 4096,
        ..Limits::default()
    });
    let dag = s.expand(&input, &mut b)?.expression;
    assert!(dag.node_count() < 60);
    assert!(latex(&dag, &mut b).is_err());
    assert_eq!(b.check(), Err(Resource::Output));
    Ok(())
}

#[test]
fn deeply_recursive_calls_terminate_without_consuming_the_host_stack() -> Result<()> {
    let s = program()?.define("z(x)", "z(x)", Timing::Delayed, &mut Budget::default())?;
    let mut b = Budget::new(Limits {
        depth: 2500,
        ..Limits::BATCH
    });
    assert!(matches!(
        s.expand("z(1)", &mut b),
        Err(Error::Resource(Resource::Depth))
    ));
    let mut b = s.budget();
    assert!(s.expand(r"\operatorname{if}(1=1,7,z(1))", &mut b).is_ok());
    assert!(s.expand(r"x\mapsto z(x)", &mut b)?.contains_function);
    assert!(matches!(
        s.expand(r"\operatorname{list}(1,z(1))", &mut b),
        Err(Error::Resource(Resource::Depth))
    ));
    let mut b = s.budget();
    b.cancellation().cancel();
    assert!(matches!(
        s.expand("1", &mut b),
        Err(Error::Resource(Resource::Cancelled))
    ));
    Ok(())
}
