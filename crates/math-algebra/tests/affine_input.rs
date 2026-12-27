use math_algebra::{Budget, Error, Limits, LinearSystem, Q, Result};
use math_kernel::{Builder, op};

#[test]
fn shared_terms_and_duplicate_equations_preserve_multiplicity() -> Result<()> {
    let b = &mut Budget::new(Limits::INTERACTIVE);
    let mut f = Builder::new()?;
    let x = f.user("x", b)?;
    let y = f.user("y", b)?;
    let sum = f.call(op::ADD, &[x, y], b)?;
    let twice = f.call(op::ADD, &[sum, sum], b)?;
    let two = f.number("2", b)?;
    let three = f.number("3", b)?;
    let half = f.call(op::DIV, &[sum, two], b)?;
    let a = f.call(op::EQ, &[twice, three], b)?;
    let d = f.call(op::EQ, &[half, x], b)?;
    let root = f.call("System", &[a, d, a], b)?;
    let expr = f.freeze(root)?;
    let table = LinearSystem::read(&expr, &["y", "x"], b)?;
    let p = Q::ratio(1, 2)?;
    assert_eq!(
        table.matrix,
        vec![
            vec![Q::from(2); 2],
            vec![p.clone(), p.neg()],
            vec![Q::from(2); 2]
        ]
    );
    assert_eq!(table.rhs, vec![Q::from(3), Q::zero(), Q::from(3)]);
    for names in [&["x", "x"][..], &["x"], &["x", ""], &[]] {
        assert!(LinearSystem::read(&expr, names, b).is_err());
    }
    Ok(())
}

#[test]
fn cancellation_cannot_hide_a_pole_or_nonaffine_product() -> Result<()> {
    for (op, bad) in [(op::DIV, true), (op::MUL, true), (op::ADD, false)] {
        let b = &mut Budget::new(Limits::INTERACTIVE);
        let mut f = Builder::new()?;
        let x = f.user("x", b)?;
        let y = f.user("y", b)?;
        let v = f.call(op, &[x, y], b)?;
        let z = f.call(op::SUB, &[v, v], b)?;
        let m = f.call(op::MUL, &[z, x], b)?;
        let root = f.call(op::EQ, &[m, z], b)?;
        let res = LinearSystem::read(&f.freeze(root)?, &["y", "x"], b);
        assert_eq!(matches!(res, Err(Error::Unsupported(_))), bad);
        if !bad {
            let table = res?;
            assert_eq!(table.matrix, vec![vec![Q::zero(), Q::zero()]]);
        }
    }
    Ok(())
}

#[test]
fn explicit_augmented_rows_have_one_extra_closed_scalar() -> Result<()> {
    let b = &mut Budget::new(Limits::INTERACTIVE);
    let mut f = Builder::new()?;
    let x = f.user("x", b)?;
    let zero = f.call(op::SUB, &[x, x], b)?;
    let one = f.number("1", b)?;
    let half = f.number("0.5", b)?;
    let row = f.call(op::LIST, &[one, half], b)?;
    let other = f.call(op::LIST, &[zero, half], b)?;
    let good = f.call(op::MATRIX, &[row, row], b)?;
    let bad = f.call(op::MATRIX, &[row, other], b)?;
    let all = f.call(op::LIST, &[good, bad], b)?;
    let graph = f.freeze(all)?;
    let table = LinearSystem::read(&graph.at(good)?, &["u"], b)?;
    assert_eq!(table.rhs, vec![Q::ratio(1, 2)?; 2]);
    assert!(LinearSystem::read(&graph.at(good)?, &["u", "v"], b).is_err());
    assert!(LinearSystem::read(&graph.at(bad)?, &["x"], b).is_err());
    assert!(LinearSystem::read(&graph, &["x"], b).is_err());
    Ok(())
}

#[test]
fn strict_arguments_can_be_discarded_only_after_totality_checks() -> Result<()> {
    let b = &mut Budget::new(Limits::INTERACTIVE);
    let mut f = Builder::new()?;
    let x = f.user("x", b)?;
    let zero = f.number("0", b)?;
    let v = f.call(op::DIV, &[zero, x], b)?;
    let strict = f.call(op::REQUIRE, &[zero, x, x], b)?;
    let undefined = f.call(op::REQUIRE, &[zero, v], b)?;
    let lhs = f.call(op::EQ, &[x, strict], b)?;
    let rhs = f.call(op::EQ, &[x, undefined], b)?;
    let all = f.call("System", &[lhs, rhs], b)?;
    let graph = f.freeze(all)?;
    let table = LinearSystem::read(&graph.at(lhs)?, &["x"], b)?;
    assert_eq!(table.matrix, vec![vec![Q::one()]]);
    assert!(LinearSystem::read(&graph, &["x"], b).is_err());
    Ok(())
}
