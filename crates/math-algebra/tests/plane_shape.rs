//! Exact finite plane representations, including nonreduced fibers.
use math_algebra::{Budget, Limits, PlaneShape, Poly, Q, separate_plane};

type Test<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

fn p(terms: &[i64]) -> Poly {
    Poly::from_coefficients(terms.iter().copied().map(Q::from).collect())
}

fn row(coefs: &[&[i64]]) -> Vec<Poly> {
    coefs.iter().map(|k| p(k)).collect()
}

fn separate(input: &[Vec<Poly>]) -> Test<PlaneShape> {
    Ok(separate_plane(input, &mut Budget::default())?.ok_or("no separating form")?)
}

fn check_grid(a: &PlaneShape, roots: &[i64]) -> Test {
    let b = &mut Budget::default();
    let mut expected = Poly::one();
    for &x in roots {
        for &y in roots {
            let t = x + a.shear * y;
            assert_eq!(a.ordinate.eval(&Q::from(t), b)?, Q::from(y));
            expected = expected.mul(&p(&[-t, 1]), b)?;
        }
    }
    assert_eq!(a.eliminant, expected);
    Ok(())
}

#[test]
fn several_slopes_can_identify_distinct_points() -> Test {
    // At slopes 0, ±1 at least two of (±1,±1) have the same image.
    let f = row(&[&[-2, 0, 1], &[], &[1]]);
    let g = row(&[&[-3, 0, 1], &[], &[2]]);
    let a = separate(&[f, g])?;
    assert!(a.shear.unsigned_abs() >= 2);
    assert_eq!(a.power, 1);
    check_grid(&a, &[-1, 1])
}

#[test]
fn independent_axes_and_redundant_equations_share_one_parameter() -> Test {
    let f = row(&[&[0, -1, 0, 1]]);
    let g = row(&[&[], &[-1], &[], &[1]]);
    let a = separate(&[vec![], g.clone(), f, g])?;
    assert!(a.shear.unsigned_abs() >= 3);
    check_grid(&a, &[-1, 0, 1])
}

#[test]
fn nilpotents_require_a_power_in_the_lifting_identity() -> Test {
    // At the origin, the ideal contains y² and excludes every
    // nonzero affine linear form. The geometric point occurs once.
    let a = separate(&[row(&[&[0, 0, 1]]), row(&[&[], &[], &[1]])])?;
    assert_eq!(a.eliminant, Poly::variable());
    assert!(a.ordinate.is_zero());
    assert_eq!(a.power, 2);
    Ok(())
}

#[test]
fn conditions_on_the_remaining_rows_remove_extraneous_projections() -> Test {
    let mut f = vec![
        row(&[&[-1, 0, 1]]),
        row(&[&[-1], &[], &[1]]),
        row(&[&[0, 1], &[-1]]),
    ];
    let a = separate(&f)?;
    let b = &mut Budget::default();
    assert_eq!(a.eliminant.degree(), Some(2));
    for v in [-1, 1] {
        let t = Q::from(v * (a.shear + 1));
        assert_eq!(a.ordinate.eval(&t, b)?, Q::from(v));
        assert!(a.eliminant.eval(&t, b)?.is_zero());
    }
    f.push(row(&[&[0, 1]]));
    assert!(separate(&f)?.eliminant.is_one());
    Ok(())
}

#[test]
fn algebraic_images_can_have_higher_degree_than_the_original_rows() -> Test {
    // x³ = 2 and y² = 3 have six distinct complex points.
    let a = separate(&[row(&[&[-2, 0, 0, 1]]), row(&[&[-3], &[], &[1]])])?;
    let b = &mut Budget::default();
    let x = Poly::variable().sub(&a.ordinate.scale(&Q::from(a.shear), b)?, b)?;
    assert_eq!(a.eliminant.degree(), Some(6));
    for (p, n, c) in [(x, 3, 2), (a.ordinate, 2, 3)] {
        let r = p.pow(n, b)?.div_rem(&a.eliminant, b)?.1;
        assert_eq!(r, Poly::constant(Q::from(c)));
    }
    Ok(())
}

#[test]
fn infinite_systems_and_budget_exhaustion_are_distinct() -> Test {
    let f = row(&[&[0, 0, 1], &[], &[1]]);
    assert!(separate_plane(&[f.clone(), f.clone()], &mut Budget::default())?.is_none());
    let mut tiny = Budget::new(Limits {
        operations: 0,
        ..Limits::default()
    });
    assert!(separate_plane(&[f.clone(), f], &mut tiny).is_err());
    Ok(())
}

#[test]
fn the_same_witness_power_covers_both_simple_and_multiple_points() -> Test {
    // At x=0 the local equations are (x²,y²). At x=1 the row
    // xy=0 makes the fiber simple. Both points have ordinate 0.
    let a = separate(&[
        row(&[&[0, 0, -1, 1]]),
        row(&[&[], &[0, 1], &[1]]),
        row(&[&[], &[0, 1]]),
    ])?;
    assert_eq!(a.power, 2);
    assert_eq!(a.eliminant, p(&[0, -1, 1]));
    assert!(
        a.ordinate
            .div_rem(&a.eliminant, &mut Budget::default())?
            .1
            .is_zero()
    );
    Ok(())
}

#[test]
fn every_pair_can_share_a_curve_in_a_finite_intersection() -> Test {
    // xy = x(x+y-1) = y(x+y-1) = 0.
    let a = separate(&[
        row(&[&[], &[0, 1]]),
        row(&[&[0, -1, 1], &[0, 1]]),
        row(&[&[], &[-1, 1], &[1]]),
    ])?;
    let b = &mut Budget::default();
    assert_eq!(a.eliminant.degree(), Some(3));
    for (x, y) in [(0, 0), (1, 0), (0, 1)] {
        let t = Q::from(x + y * a.shear);
        assert!(a.eliminant.eval(&t, b)?.is_zero());
        assert_eq!(a.ordinate.eval(&t, b)?, Q::from(y));
    }
    Ok(())
}

#[test]
fn a_contradiction_witness_retains_the_original_row_indices() -> Test {
    let a = separate(&[vec![], row(&[&[0, 1]]), row(&[&[5], &[]])])?;
    assert!(a.eliminant.is_one());
    assert_eq!(a.eliminate, vec![vec![], vec![], vec![Poly::one()]]);
    assert!(separate_plane(&[vec![]], &mut Budget::default())?.is_none());
    Ok(())
}

#[test]
fn interpolation_returns_coefficients_in_increasing_y_degree() -> Test {
    // At y=0,1,2,3 evaluate x² + (1-x)y + x y².
    let mut samples = row(&[&[0, 0, 1], &[1, 0, 1], &[2, 2, 1], &[3, 6, 1]]);
    math_algebra::interpolate_consecutive(&mut samples, &mut Budget::default())?;
    assert_eq!(samples, row(&[&[0, 0, 1], &[1, -1], &[0, 1], &[]]));
    Ok(())
}
