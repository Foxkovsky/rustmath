use math_kernel::{Budget, Builder, Error, Id, Namespace, Term, op};

fn tree_reference(a: &mut Builder, id: Id, b: &mut Budget) -> Result<Id, Error> {
    let Term::Apply { head, args } = a.term(id)?.clone() else {
        return Ok(id);
    };
    if let [l, r] = args.as_ref()
        && a.term(head)?.as_system() == Some(op::SUB)
        && l == r
    {
        return a.call(op::ADD, &[*l, *l], b);
    }
    let children = args
        .iter()
        .map(|&x| tree_reference(a, x, b))
        .collect::<Result<Vec<_>, _>>()?;
    a.apply(head, &children, b)
}

#[test]
fn shared_graph_agrees_with_an_uncached_tree_walk() -> Result<(), Error> {
    let mut seed = 0x812d_0401_u32;
    for _ in 0..96 {
        let b = &mut Budget::default();
        let mut a = Builder::new()?;
        let x = a.user("x", b)?;
        let y = a.user("y", b)?;
        let mut graph = vec![x, y];
        for i in 0..14 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let take = |index: u32| graph[(index as usize) % graph.len()];
            let l = take(seed >> 8);
            let r = if seed.is_multiple_of(3) {
                l
            } else {
                take(seed >> 16)
            };
            let op = if i % 3 == 1 { op::ADD } else { op::SUB };
            graph.push(a.call(op, &[l, r], b)?);
        }
        let p = a.call(op::PATTERN, &[x], b)?;
        let pattern = a.call(op::SUB, &[p, p], b)?;
        let template = a.call(op::ADD, &[p, p], b)?;
        let subject = a.call(op::LIST, &graph, b)?;
        let want = tree_reference(&mut a, subject, b)?;
        let edit = a.replace_all(subject, pattern, template, b)?;
        assert_eq!(edit.root, want, "seed {seed}");
    }
    Ok(())
}

#[test]
fn outermost_match_runs_once_and_a_shared_child_stays_shared() -> Result<(), Error> {
    let b = &mut Budget::default();
    let mut a = Builder::new()?;
    let x = a.user("x", b)?;
    let p = a.call(op::PATTERN, &[x], b)?;
    let pattern = a.call(op::NEG, &[p], b)?;
    let template = a.call(op::NEG, &[pattern], b)?;
    let neg = a.call(op::NEG, &[x], b)?;
    let subject = a.call(op::ADD, &[neg, neg], b)?;
    let edit = a.replace_all(subject, pattern, template, b)?;
    assert_eq!(edit.matches, 1);
    let twice = a.call(op::NEG, &[neg], b)?;
    assert_eq!(edit.root, a.call(op::ADD, &[twice, twice], b)?);
    let collapse = a.replace_all(twice, pattern, p, b)?;
    assert_eq!(collapse.root, neg);
    assert_eq!(collapse.matches, 1);
    Ok(())
}

#[test]
fn unbound_holes_foreign_ids_and_binders_are_rejected_before_matching() -> Result<(), Error> {
    let b = &mut Budget::default();
    let mut a = Builder::new()?;
    let x = a.user("x", b)?;
    let y = a.user("y", b)?;
    let p = a.call(op::PATTERN, &[x], b)?;
    let foreign = Builder::new()?.user("x", b)?;
    let lambda = a.call(op::LAMBDA, &[x, y], b)?;
    let computed_head = a.apply(p, &[x], b)?;
    let symbolic = a.symbol(Namespace::System, op::NEG, b)?;
    let nested = a.apply(symbolic, &[lambda], b)?;
    for (input, pattern, out) in [
        (y, x, p),
        (x, x, lambda),
        (nested, p, x),
        (computed_head, p, y),
    ] {
        assert_eq!(
            a.replace_all(input, pattern, out, b),
            Err(Error::InvalidRule)
        );
    }
    assert_eq!(a.replace_all(x, p, foreign, b), Err(Error::ForeignId));
    Ok(())
}
