use math_algebra::{Budget, Error, Limits, Q, Result, determinant, rref};
use math_kernel::Resource;

fn row(xs: &[i64]) -> Vec<Q> {
    xs.iter().copied().map(Q::from).collect()
}

#[test]
fn dependent_and_zero_columns_do_not_move_later_pivots() -> Result<()> {
    let b = &mut Budget::default();
    let a = vec![
        row(&[0, 0, 0, 5, 15]),
        row(&[0, 2, 4, 0, -6]),
        row(&[0, 2, 4, 5, 9]),
    ];
    let reduced = rref(&a, b)?;
    assert_eq!(reduced.pivots, vec![1, 3]);
    assert_eq!(
        reduced.matrix,
        vec![row(&[0, 1, 2, 0, -3]), row(&[0, 0, 0, 1, 3]), row(&[0; 5])]
    );
    assert_eq!(rref(&reduced.matrix, b)?, reduced);
    let incompatible = rref(&[row(&[1, 2, 3]), row(&[2, 4, 7])], b)?;
    assert_eq!(incompatible.pivots, vec![0, 2]);
    assert_eq!(incompatible.matrix, vec![row(&[1, 2, 0]), row(&[0, 0, 1])]);
    Ok(())
}

#[test]
fn signed_volume_undoes_column_scales_and_row_permutations() -> Result<()> {
    let b = &mut Budget::default();
    let half = Q::ratio(1, 2)?;
    let third = Q::ratio(1, 3)?;
    let mut a = vec![vec![Q::zero(), third.clone()], vec![half, Q::zero()]];
    assert_eq!(determinant(&a, b)?, Q::ratio(-1, 6)?);
    a.swap(0, 1);
    assert_eq!(determinant(&a, b)?, Q::ratio(1, 6)?);
    let dense = vec![row(&[0, 0, -2]), row(&[5, 0, 3]), row(&[1, 7, 9])];
    assert_eq!(determinant(&dense, b)?, Q::from(-70));
    assert_eq!(determinant(&[row(&[1, 2]), row(&[-2, -4])], b)?, Q::zero());
    let f = vec![
        vec![third.clone(), Q::one(), Q::zero()],
        vec![third, Q::one(), Q::one()],
    ];
    let r = rref(&f, b)?;
    assert_eq!(r.matrix, vec![row(&[1, 3, 0]), row(&[0, 0, 1])]);
    Ok(())
}

#[test]
fn empty_and_malformed_inputs_are_distinct_from_interrupted_computations() -> Result<()> {
    let b = &mut Budget::default();
    assert_eq!(determinant(&[], b)?, Q::one());
    assert!(rref(&[], b)?.pivots.is_empty());
    assert_eq!(rref(&[vec![], vec![]], b)?.matrix.len(), 2);
    assert!(rref(&[row(&[1, 0]), row(&[0])], b).is_err());
    assert!(determinant(&[row(&[1, 2])], b).is_err());
    let mut tiny = Budget::new(Limits {
        operations: 1,
        ..Limits::INTERACTIVE
    });
    assert_eq!(
        determinant(&[row(&[0, 0]), row(&[0, 0])], &mut tiny),
        Err(Error::Resource(Resource::Operations))
    );
    Ok(())
}
