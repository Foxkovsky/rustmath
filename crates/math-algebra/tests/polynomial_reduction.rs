//! Rank and consistency depend on different polynomial conditions.
use math_algebra::{Budget, Limits, Poly, Q, polynomial_rank, polynomial_reduce};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

fn p(c: &[i64]) -> Poly {
    Poly::from_coefficients(c.iter().copied().map(Q::from).collect())
}

#[test]
fn the_final_minor_can_survive_a_zero_intermediate_pivot() -> Result {
    let b = &mut Budget::default();
    let a = vec![
        vec![p(&[0, 1]), p(&[1]), p(&[1]), p(&[0, 1])],
        vec![p(&[1, 1]), p(&[1]), p(&[0]), p(&[2])],
    ];
    let r = polynomial_reduce(&a, 2, b)?;
    assert_eq!(r.pivots, [0, 1]);
    assert_eq!(r.order, [0, 1]);
    assert_eq!(r.scale, p(&[-1]));
    assert_eq!(
        r.rows,
        [
            vec![p(&[-1]), p(&[]), p(&[1]), p(&[-2, 1])],
            vec![p(&[]), p(&[-1]), p(&[-1, -1]), p(&[0, 1, -1])],
        ]
    );
    Ok(())
}

#[test]
fn skipped_columns_and_swaps_preserve_the_original_row_indices() -> Result {
    let a = vec![
        vec![p(&[]), p(&[]), p(&[]), p(&[0, 1]), p(&[1])],
        vec![p(&[]), p(&[1]), p(&[0, 1]), p(&[2]), p(&[0, 1])],
        vec![p(&[]), p(&[]), p(&[]), p(&[]), p(&[1, -1])],
    ];
    let r = polynomial_reduce(&a, 4, &mut Budget::default())?;
    assert_eq!(r.pivots, [1, 3]);
    assert_eq!(r.order, [1, 0, 2]);
    assert_eq!(r.scale, p(&[0, 1]));
    // At t = 0 the residual vanishes along with the minor.
    // The first original row still says 0 = 1.
    assert_eq!(
        r.rows,
        [
            vec![p(&[]), p(&[0, 1]), p(&[0, 0, 1]), p(&[]), p(&[-2, 0, 1])],
            vec![p(&[]), p(&[]), p(&[]), p(&[0, 1]), p(&[1])],
            vec![p(&[]), p(&[]), p(&[]), p(&[]), p(&[0, 1, -1])],
        ]
    );
    Ok(())
}

#[test]
fn a_convenient_minor_can_have_more_zeros_than_the_rank_divisor() -> Result {
    let b = &mut Budget::default();
    let a = vec![
        vec![p(&[0, 1]), p(&[-1, 1]), p(&[])],
        vec![p(&[]), p(&[]), p(&[0, 0, 1])],
        vec![p(&[]), p(&[]), p(&[0, 0, 0, 1])],
        vec![p(&[0, 0, 1]), p(&[0, -1, 1]), p(&[])],
    ];
    let q = polynomial_reduce(&a, 3, b)?;
    assert_eq!(q.scale, p(&[0, 0, 0, 1]));
    let r = polynomial_rank(&a, b)?;
    assert_eq!(r.generic, 2);
    assert_eq!(r.divisor, p(&[0, 0, 1]));
    let transposed: Vec<Vec<_>> = (0..3)
        .map(|j| a.iter().map(|r| r[j].clone()).collect())
        .collect();
    assert_eq!(polynomial_rank(&transposed, b)?, r);
    Ok(())
}

#[test]
fn rectangular_full_rank_can_hold_everywhere_with_no_constant_maximal_minor() -> Result {
    let a = vec![
        vec![p(&[0, 1]), p(&[])],
        vec![p(&[-1, 1]), p(&[])],
        vec![p(&[]), p(&[1])],
    ];
    let rank = polynomial_rank(&a, &mut Budget::default())?;
    assert_eq!(rank.generic, 2);
    assert!(rank.divisor.is_one());
    Ok(())
}

#[test]
fn rank_zero_uses_the_empty_minor_and_retains_rhs_obligations() -> Result {
    let b = &mut Budget::default();
    let a = vec![vec![p(&[]), p(&[2, 3])], vec![p(&[]), p(&[8])]];
    let q = polynomial_reduce(&a, 1, b)?;
    assert!(q.pivots.is_empty());
    assert!(q.scale.is_one());
    assert_eq!(q.rows, a);
    for a in [vec![], vec![vec![]], vec![vec![p(&[])]]] {
        let rank = polynomial_rank(&a, b)?;
        assert_eq!(rank.generic, 0);
        assert!(rank.divisor.is_one());
    }
    assert!(polynomial_reduce(&a, 3, b).is_err());
    assert!(polynomial_rank(&[vec![], vec![Poly::one()]], b).is_err());
    let mut tiny = Budget::new(Limits {
        operations: 1,
        ..Limits::INTERACTIVE
    });
    assert!(polynomial_reduce(&a, 1, &mut tiny).is_err());
    Ok(())
}
