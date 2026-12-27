use math_kernel::{
    Budget, Builder, Context, Edge, Error, Interpretation, Limits, Namespace, Profile, Resource,
    Term, op,
};
use std::time::Duration;

#[test]
fn replacing_one_occurrence_preserves_sharing_and_the_old_root() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut a = Builder::new()?;
    let x = a.user("x", &mut b)?;
    let one = a.number("1", &mut b)?;
    assert_eq!(one, a.number("001.00", &mut b)?);
    let sum = a.call(op::ADD, &[x, one], &mut b)?;
    let same = a.call(op::ADD, &[x, one], &mut b)?;
    assert_eq!(sum, same);
    let two = a.number("2", &mut b)?;
    let square = a.call(op::POW, &[sum, two], &mut b)?;
    let both = a.call(op::ADD, &[square, square], &mut b)?;
    let old_count = a.node_count();
    let new_root = a.replace(both, &[Edge::Arg(1), Edge::Arg(0)], x, &mut b)?;
    assert_eq!(a.node_count(), old_count + 2);
    assert_eq!(
        a.replace(both, &[Edge::Arg(2)], x, &mut b),
        Err(Error::InvalidPath)
    );
    let graph = a.freeze(both)?;
    let edited = graph.at(new_root)?;
    let second = [Edge::Arg(1), Edge::Arg(0)];
    assert_eq!(graph.select(&second, &mut b)?.root(), sum);
    assert_eq!(edited.select(&second, &mut b)?.root(), x);
    assert_eq!(edited.select(&[Edge::Arg(0)], &mut b)?.root(), square);
    assert!(!graph.structural_eq(&edited, &mut b)?);
    Ok(())
}

#[test]
fn arena_boundaries_are_checked_even_when_indices_match() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut left = Builder::new()?;
    let mut right = Builder::new()?;
    let x = left.user("x", &mut b)?;
    let y = right.user("y", &mut b)?;
    assert_eq!(left.apply(x, &[y], &mut b), Err(Error::ForeignId));
    assert_eq!(left.apply(y, &[x], &mut b), Err(Error::ForeignId));
    assert_eq!(right.replace(y, &[], x, &mut b), Err(Error::ForeignId));
    assert!(matches!(left.freeze(y), Err(Error::ForeignId)));
    Ok(())
}

#[test]
fn general_heads_and_reserved_names_are_distinct() -> Result<(), Error> {
    let mut a = Builder::new()?;
    let mut b = Budget::default();
    let user = a.user(op::ADD, &mut b)?;
    let builtin = a.symbol(Namespace::System, op::ADD, &mut b)?;
    let x = a.user("x", &mut b)?;
    let f = a.apply(user, &[x], &mut b)?;
    let nested = a.apply(f, &[x], &mut b)?;
    let changed = a.replace(nested, &[Edge::Head, Edge::Head], builtin, &mut b)?;
    let expr = a.freeze(changed)?;
    assert_eq!(
        expr.select(&[Edge::Head, Edge::Head], &mut b)?.root(),
        builtin
    );
    assert_eq!(expr.names(&mut b)?.len(), 1);
    assert_eq!(expr.at(nested)?.names(&mut b)?.len(), 2);
    Ok(())
}

#[test]
fn import_is_linear_in_reachable_storage_on_a_shared_exponential_tree() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut a = Builder::new()?;
    a.user("unused", &mut b)?;
    let mut root = a.user("x", &mut b)?;
    for _ in 0..80 {
        root = a.call(op::ADD, &[root, root], &mut b)?;
    }
    let before = a.freeze(root)?;
    let mut new = Builder::new()?;
    let imported = new.import(&before, &mut b)?;
    let after = new.freeze(imported)?;
    assert_eq!(before.node_count(), 83);
    assert_eq!(after.node_count(), 82);
    assert!(before.structural_eq(&after, &mut b)?);
    assert!(b.usage().operations < 5000);
    assert_eq!(after.depth(), 81);
    Ok(())
}

#[test]
fn context_branches_do_not_share_edits() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut a = Builder::new()?;
    let x = a.user("x", &mut b)?;
    let zero = a.number("0", &mut b)?;
    let cond = a.call(op::GT, &[x, zero], &mut b)?;
    let premise = a.freeze(cond)?;
    let root = Context::new(Interpretation::Programmable, Profile::Batch);
    let fork = root.clone();
    assert!(fork.same_snapshot(&root));
    let assumed = fork.assuming(premise.clone(), &mut b)?;
    let defined = fork.define("f", &["x"], premise.at(x)?, true, &mut b)?;
    assert!(!assumed.same_snapshot(&defined));
    assert!(root.assumptions().is_empty() && defined.assumptions().is_empty());
    assert_eq!(assumed.assumptions().len(), 1);
    assert!(assumed.binding("f").is_none());
    assert!(
        defined
            .binding("f")
            .is_some_and(|f| f.is_delayed() && f.body().root() == x)
    );
    assert!(matches!(
        root.define("g", &["x", "x"], premise, true, &mut b),
        Err(Error::InvalidSymbol)
    ));
    Ok(())
}

#[test]
fn distinct_resource_failures_are_sticky_and_cannot_wrap() -> Result<(), Error> {
    let mut b = Budget::new(Limits {
        operations: u64::MAX,
        ..Limits::default()
    });
    b.work(u64::MAX)?;
    assert_eq!(b.work(1), Err(Resource::Operations));
    assert_eq!(b.reserve(0), Err(Resource::Operations));
    assert_eq!(Budget::default().depth(usize::MAX), Err(Resource::Depth));
    assert_eq!(
        Budget::default().bits(usize::MAX),
        Err(Resource::IntegerBits)
    );
    assert_eq!(Budget::default().reserve(usize::MAX), Err(Resource::Memory));
    assert_eq!(Budget::default().input(usize::MAX), Err(Resource::Input));
    assert_eq!(Budget::default().output(usize::MAX), Err(Resource::Output));
    let mut timed = Budget::new(Limits {
        timeout: Duration::ZERO,
        ..Limits::default()
    });
    assert_eq!(timed.check(), Err(Resource::Time));
    let mut tiny = Budget::new(Limits {
        nodes: 1,
        ..Limits::default()
    });
    let mut a = Builder::new()?;
    let x = a.user("x", &mut tiny)?;
    assert_eq!(a.user("x", &mut tiny)?, x);
    assert_eq!(
        a.user("y", &mut tiny),
        Err(Error::Resource(Resource::Nodes))
    );
    assert_eq!(Limits::BATCH.restricted_by(Limits::MOBILE), Limits::MOBILE);
    Ok(())
}

#[test]
fn cancellation_reaches_the_computation_from_another_thread() {
    let mut b = Budget::default();
    let handle = b.cancellation();
    std::thread::scope(|s| {
        s.spawn(move || handle.cancel());
    });
    assert_eq!(b.check(), Err(Resource::Cancelled));
}

#[test]
fn literals_are_canonical_and_exact() -> Result<(), Error> {
    let mut a = Builder::new()?;
    let mut b = Budget::default();
    for invalid in ["", "-2", "1.2.3", "+3", ".5", "2.", "NaN", "1e2"] {
        assert_eq!(a.number(invalid, &mut b), Err(Error::InvalidNumber));
    }
    let n = a.number("0001.0012000", &mut b)?;
    assert!(matches!(a.term(n)?,Term::Number(x) if x.as_ref()=="1.0012"));
    assert_eq!(a.user("", &mut b), Err(Error::InvalidSymbol));
    Ok(())
}

#[test]
fn postorder_follows_operands_and_visits_shared_children_once() -> Result<(), Error> {
    let mut b = Budget::default();
    let mut builder = Builder::new()?;
    let x = builder.user("x", &mut b)?;
    let _unused = builder.user("z", &mut b)?;
    let two = builder.number("2", &mut b)?;
    let mul = builder.symbol(Namespace::System, op::MUL, &mut b)?;
    let add = builder.symbol(Namespace::System, op::ADD, &mut b)?;
    let doubled = builder.apply(mul, &[two, x], &mut b)?;
    let parent = builder.apply(add, &[doubled, x, doubled], &mut b)?;
    let graph = builder.freeze(parent)?;
    assert_eq!(
        graph.postorder(&mut b)?,
        [add, mul, two, x, doubled, parent]
    );
    Ok(())
}

#[test]
fn simultaneous_import_swaps_names_once_and_preserves_every_shared_edge() -> Result<(), Error> {
    use std::collections::BTreeMap;
    let b = &mut Budget::default();
    let mut source = Builder::new()?;
    let x = source.user("x", b)?;
    let y = source.user("y", b)?;
    let d = source.call(op::SUB, &[x, y], b)?;
    let z = source.call(op::DIV, &[d, d], b)?;
    let expr = source.freeze(z)?;
    let mut out = Builder::new()?;
    let a = out.user("x", b)?;
    let q = out.user("y", b)?;
    let next = out.import_with(
        &expr,
        &BTreeMap::from([("x", q), ("y", a), (op::DIV, a)]),
        b,
    )?;
    let rev = out.call(op::SUB, &[q, a], b)?;
    let both = out.call(op::DIV, &[rev, rev], b)?;
    assert_eq!(next, both);
    let at_x = expr.at(x)?;
    assert_eq!(
        out.import_with(&at_x, &BTreeMap::from([("x", y)]), b),
        Err(Error::ForeignId)
    );
    assert_eq!(
        out.import_with(&at_x, &BTreeMap::from([("x", rev)]), b)?,
        rev
    );
    Ok(())
}
