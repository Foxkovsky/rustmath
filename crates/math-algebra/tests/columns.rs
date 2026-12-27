use math_algebra::{
    Budget, ColumnBasis, Error, Limits, LinearSolution, Minor, Q, Reduction, Result, SpanTest,
    solve_linear,
};
use math_kernel::Resource;

fn qs(x: &[i64]) -> Vec<Q> {
    x.iter().copied().map(Q::from).collect()
}

fn dot(x: &[Q], y: &[Q], b: &mut Budget) -> Result<Q> {
    assert_eq!(x.len(), y.len());
    x.iter()
        .zip(y)
        .try_fold(Q::zero(), |sum, (a, d)| sum.add(&a.mul(d, b)?, b))
}

fn rank_check(a: &[Vec<Q>], m: &Minor, b: &mut Budget) -> Result<()> {
    let n = m.rows.len();
    assert_eq!(m.columns.len(), n);
    assert_eq!(m.lu.len(), n);
    for (i, &row) in m.rows.iter().enumerate() {
        assert_eq!(m.lu[i].len(), n);
        assert!(!m.lu[i][i].is_zero());
        for (j, &col) in m.columns.iter().enumerate() {
            let mut s = Q::zero();
            for k in 0..=i.min(j) {
                let v = if k == i {
                    m.lu[k][j].clone()
                } else {
                    m.lu[i][k].mul(&m.lu[k][j], b)?
                };
                s = s.add(&v, b)?;
            }
            assert_eq!(s, a[row][col]);
        }
    }
    Ok(())
}

fn check(a: &[Vec<Q>], rhs: &[Q], b: &mut Budget) -> Result<Option<usize>> {
    match solve_linear(a, rhs, b)? {
        LinearSolution::Affine {
            origin,
            directions,
            minor,
        } => {
            rank_check(a, &minor, b)?;
            for (row, target) in a.iter().zip(rhs) {
                assert_eq!(&dot(row, &origin, b)?, target);
                for v in &directions {
                    assert!(dot(row, v, b)?.is_zero())
                }
            }
            let free = (0..origin.len())
                .filter(|i| !minor.columns.contains(i))
                .collect::<Vec<_>>();
            assert_eq!(directions.len(), free.len());
            for (j, &index) in free.iter().enumerate() {
                assert!(origin[index].is_zero());
                for (i, v) in directions.iter().enumerate() {
                    assert_eq!(v[index], Q::from(i64::from(i == j)));
                }
            }
            Ok(Some(minor.columns.len()))
        }
        LinearSolution::Empty { contradiction } => {
            assert_eq!(dot(&contradiction, rhs, b)?, Q::one());
            for j in 0..a[0].len() {
                let column = a.iter().map(|row| row[j].clone()).collect::<Vec<_>>();
                assert_eq!(dot(&contradiction, &column, b)?, Q::zero());
            }
            Ok(None)
        }
    }
}

#[test]
fn pivot_permutation_scales_and_contradiction() -> Result<()> {
    let b = &mut Budget::default();
    let a = [
        qs(&[2, 1]),
        vec![Q::one(), Q::ratio(1, 3)?],
        vec![Q::ratio(3, 2)?, Q::ratio(4, 3)?],
    ];
    let rhs = qs(&[0, 0, 1]);
    assert_eq!(check(&a, &rhs, b)?, None);
    assert_eq!(
        solve_linear(&a, &rhs, b)?,
        LinearSolution::Empty {
            contradiction: vec![Q::ratio(-5, 2)?, Q::ratio(7, 2)?, Q::one()]
        }
    );
    let x = vec![Q::ratio(3, 7)?, Q::ratio(-4, 11)?];
    let rhs = a
        .iter()
        .map(|r| dot(r, &x, b))
        .collect::<Result<Vec<_>>>()?;
    assert_eq!(check(&a, &rhs, b)?, Some(2));
    Ok(())
}

#[test]
fn ranks_include_zero_and_free_columns_before_later_pivots() -> Result<()> {
    let b = &mut Budget::default();
    let zero = vec![qs(&[0, 0, 0]); 2];
    assert_eq!(check(&zero, &qs(&[0, 0]), b)?, Some(0));
    assert_eq!(check(&zero, &qs(&[0, -2]), b)?, None);
    let a = [qs(&[0, 4, 8, -2, 7]), qs(&[0, 0, 0, 3, -4])];
    assert_eq!(check(&a, &qs(&[3, 7]), b)?, Some(2));
    let diagonal = [qs(&[3, 0, 0]), qs(&[0, 5, 0]), qs(&[0, 0, -7])];
    assert_eq!(check(&diagonal, &qs(&[2, 3, 7]), b)?, Some(3));
    Ok(())
}

#[test]
fn small_rectangular_problems_with_arbitrary_dependencies() -> Result<()> {
    let mut seed = 0x5D1A_003B_u32;
    let mut entry = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        Q::ratio(
            i64::from((seed >> 19) % 11) - 5,
            1 + i64::from((seed >> 14) % 5),
        )
    };
    for rows in 1..=6 {
        for columns in 1..=7 {
            for rank in 0..=rows.min(columns) {
                let b = &mut Budget::new(Limits::BATCH);
                let mut vector = |n| (0..n).map(|_| entry()).collect::<Result<Vec<_>>>();
                let left = (0..rows)
                    .map(|_| vector(rank))
                    .collect::<Result<Vec<_>>>()?;
                let right = (0..columns)
                    .map(|_| vector(rank))
                    .collect::<Result<Vec<_>>>()?;
                let a = left
                    .iter()
                    .map(|v| {
                        right
                            .iter()
                            .map(|w| dot(v, w, b))
                            .collect::<Result<Vec<_>>>()
                    })
                    .collect::<Result<Vec<_>>>()?;
                let x = vector(columns)?;
                let valid = a
                    .iter()
                    .map(|r| dot(r, &x, b))
                    .collect::<Result<Vec<_>>>()?;
                let got = check(&a, &valid, b)?;
                assert!(got.is_some_and(|n| n <= rank));
                check(&a, &vector(rows)?, b)?;
            }
        }
    }
    Ok(())
}

#[test]
fn a_failed_reduction_does_not_mutate_the_basis() -> Result<()> {
    let b = &mut Budget::default();
    let mut basis = ColumnBasis::new(2, b)?;
    assert!(matches!(
        basis.push(&qs(&[2, 3]), b)?,
        Reduction::Independent { .. }
    ));
    let dead = &mut Budget::new(Limits {
        operations: 12,
        ..Limits::BATCH
    });
    assert_eq!(
        basis.push(&qs(&[-1, 1]), dead),
        Err(Error::Resource(Resource::Operations))
    );
    assert_eq!(basis.rank(), 1);
    assert!(basis.push(&qs(&[1]), b).is_err());
    assert_eq!(
        basis.push(&qs(&[-6, -9]), b)?,
        Reduction::Dependent {
            coefficients: qs(&[-3])
        }
    );
    assert_eq!(
        basis.express(&qs(&[4, 6]), b)?,
        SpanTest::InSpan {
            coefficients: qs(&[2])
        }
    );
    assert!(matches!(
        basis.push(&qs(&[3, 2]), b)?,
        Reduction::Independent { .. }
    ));
    assert_eq!(basis.rank(), 2);
    assert!(ColumnBasis::new(usize::MAX, b).is_err());
    Ok(())
}

#[test]
fn reject_mismatched_shapes_and_check_large_sparse_systems() -> Result<()> {
    let b = &mut Budget::default();
    assert!(solve_linear(&[], &[], b).is_err());
    assert!(solve_linear(&[qs(&[1]), qs(&[2, 3])], &qs(&[0, 1]), b).is_err());
    assert!(solve_linear(&[qs(&[1])], &qs(&[0, 1]), b).is_err());
    let n = 100;
    let mut a = vec![vec![Q::zero(); n]; n];
    for (i, r) in a.iter_mut().enumerate() {
        r[(i + 7) % n] = Q::one();
    }
    let b = &mut Budget::new(Limits::BATCH);
    let result = solve_linear(&a, &vec![Q::one(); n], b)?;
    let LinearSolution::Affine {
        origin,
        directions,
        minor,
    } = result
    else {
        return Err(Error::Invariant("unexpected contradiction"));
    };
    assert_eq!(minor.rows.len(), n);
    assert!(directions.is_empty());
    assert_eq!(origin, vec![Q::one(); n]);
    Ok(())
}

#[test]
fn an_unrepresentable_column_height_is_an_error() {
    let mut b = Budget::new(Limits {
        bytes: usize::MAX,
        operations: u64::MAX,
        ..Limits::BATCH
    });
    assert!(matches!(
        ColumnBasis::new(usize::MAX, &mut b),
        Err(Error::Resource(Resource::Memory))
    ));
}
