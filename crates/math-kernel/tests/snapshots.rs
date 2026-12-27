use math_kernel::{Budget, Builder, Context, Error, Interpretation, Limits, Profile, Resource, op};

#[test]
fn captured_scope_retains_only_relevant_globals() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut arena = Builder::new()?;
    let old = arena.number("2", &mut b)?;
    let new = arena.number("3", &mut b)?;
    let t = arena.user("t", &mut b)?;
    let a = arena.user("a", &mut b)?;
    let f = arena.user("f", &mut b)?;
    let use_a = arena.call(op::MUL, &[t, a], &mut b)?;
    let use_f = arena.apply(f, &[t], &mut b)?;
    let dag = arena.freeze(use_f)?;
    let session = Context::new(Interpretation::Programmable, Profile::Interactive)
        .assuming(dag.at(old)?, &mut b)?
        .define("t", &[], dag.at(old)?, false, &mut b)?
        .define("a", &[], dag.at(old)?, false, &mut b)?
        .define("unused", &[], dag.at(old)?, false, &mut b)?
        .define("f", &["t"], dag.at(use_a)?, true, &mut b)?
        .define("g", &["t"], dag.at(use_f)?, false, &mut b)?
        .define("a", &[], dag.at(new)?, false, &mut b)?;
    let captured = session
        .binding("g")
        .ok_or(Error::InvalidSymbol)?
        .globals(&session);
    assert_eq!(captured.binding("a").map(|d| d.body().root()), Some(old));
    assert_eq!(session.binding("a").map(|d| d.body().root()), Some(new));
    assert!(captured.binding("f").is_some());
    assert!(captured.binding("unused").is_none());
    assert!(captured.binding("t").is_none());
    assert!(captured.assumptions().is_empty());
    assert!(
        session
            .binding("f")
            .ok_or(Error::InvalidSymbol)?
            .globals(&session)
            .same_snapshot(&session)
    );
    Ok(())
}

#[test]
fn replacing_constants_drops_history_and_self_references_have_bounded_height() -> Result<(), Error>
{
    let mut b = Budget::new(Limits {
        depth: 3,
        ..Limits::default()
    });
    let mut arena = Builder::new()?;
    let name = arena.user("a", &mut b)?;
    let number = arena.number("3", &mut b)?;
    let dag = arena.freeze(name)?;
    let mut ctx = Context::default();
    for _ in 0..30 {
        ctx = ctx.define("a", &[], dag.at(number)?, false, &mut b)?;
    }
    for _ in 0..2 {
        ctx = ctx.define("a", &[], dag.clone(), false, &mut b)?;
    }
    assert!(matches!(
        ctx.define("a", &[], dag, false, &mut b),
        Err(Error::Resource(Resource::Depth))
    ));
    Ok(())
}

#[test]
fn prefix_snapshot_cannot_see_entries_created_later() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut a = Builder::new()?;
    let x = a.user("x", &mut b)?;
    let y = a.user("y", &mut b)?;
    let snapshot = a.snapshot(x, &mut b)?;
    let z = a.call(op::ADD, &[x, y], &mut b)?;
    assert_eq!(snapshot.node_count(), 1);
    assert!(matches!(snapshot.term(y), Err(Error::ForeignId)));
    assert!(matches!(snapshot.at(z), Err(Error::ForeignId)));
    assert!(snapshot.structural_eq(&a.freeze(x)?, &mut b)?);
    Ok(())
}
