//! Projection keeps every finite complex point. Real callers still
//! intersect the two coordinates with their chosen domain.
use math_algebra::{Budget, FiberProjection, Limits, Poly, Q, project_y};

type Test = std::result::Result<(), Box<dyn std::error::Error>>;

fn p(terms: &[i64]) -> Poly {
    Poly::from_coefficients(terms.iter().copied().map(Q::from).collect())
}
fn row(coefs: &[&[i64]]) -> Vec<Poly> {
    coefs.iter().map(|k| p(k)).collect()
}
fn finite(rows: &[Vec<Poly>]) -> std::result::Result<FiberProjection, Box<dyn std::error::Error>> {
    Ok(project_y(rows, &mut Budget::default())?.ok_or("missing finite projection")?)
}

#[test]
fn the_same_parameter_can_keep_several_roots_with_multiplicities() -> Test {
    // At t=±sqrt(2) the equation in y is (y²−3)². For y²=2,
    // a third equation can cut the same fibers down to y=t.
    let f = row(&[&[9], &[], &[-6], &[], &[1]]);
    let g = row(&[&[-2, 0, 1]]);
    let a = finite(&[f.clone(), g.clone()])?;
    assert_eq!(a.eliminant, g[0]);
    assert_eq!(a.fibers.len(), 1);
    assert_eq!(a.fibers[0].equation, f);
    let h = row(&[&[-2], &[], &[1]]);
    let r = row(&[&[0, -1], &[1]]);
    let b = finite(&[g.clone(), h, r.clone()])?;
    assert_eq!(b.eliminant, g[0]);
    assert_eq!(b.fibers[0].equation, r);
    Ok(())
}

#[test]
fn leading_coefficients_can_vanish_with_or_without_a_finite_intersection() -> Test {
    // The usual resultant of ty+1, ty+1+t³ vanishes at zero.
    let a = finite(&[row(&[&[1], &[0, 1]]), row(&[&[1, 0, 0, 1], &[0, 1]])])?;
    assert!(a.eliminant.is_one() && a.fibers.is_empty());
    let f = row(&[&[], &[1], &[0, 1]]);
    let b = finite(&[f, row(&[&[0, 1], &[1], &[0, 1]])])?;
    assert_eq!(b.eliminant, p(&[0, 1]));
    assert_eq!(b.fibers[0].equation, row(&[&[], &[1]]));
    Ok(())
}

#[test]
fn specialization_can_erase_a_whole_row_or_an_entire_matrix() -> Test {
    let a = finite(&[
        row(&[&[], &[], &[0, 1]]),
        row(&[&[], &[], &[1]]),
        row(&[&[1], &[1], &[1]]),
    ])?;
    assert!(a.eliminant.is_one());
    let b = finite(&[row(&[&[], &[0, 1]]), row(&[&[0, 0, 1]])])?;
    assert_eq!(b.eliminant, p(&[0, 1]));
    assert!(b.fibers[0].equation.is_empty());
    let c = finite(&[row(&[&[], &[1], &[0, 1]]), row(&[&[0, 1]])])?;
    assert_eq!(c.fibers[0].equation, row(&[&[], &[1]]));
    Ok(())
}

#[test]
fn a_common_curve_and_finitely_many_verticals_are_distinct() -> Test {
    let b = &mut Budget::default();
    let f = row(&[&[0, -1], &[1]]);
    let g = row(&[&[0, 0, -1], &[], &[1]]);
    assert!(project_y(&[f, g], b)?.is_none());
    assert!(project_y(&[], b)?.is_none());
    assert!(project_y(&[vec![], vec![Poly::zero()]], b)?.is_none());
    let a = finite(&[row(&[&[-1, 0, 1]]), row(&[&[1, -2, 1], &[]])])?;
    assert_eq!(a.eliminant, p(&[-1, 1]));
    assert_eq!(a.fibers.len(), 1);
    assert!(a.fibers[0].equation.is_empty());
    assert_eq!(finite(&[vec![Poly::one()]])?.eliminant, Poly::one());
    Ok(())
}

#[test]
fn pairwise_intersections_do_not_imply_a_common_point() -> Test {
    // The pairwise gcds are y, y-1 and y-2.
    let a = finite(&[
        row(&[&[], &[-1], &[1]]),
        row(&[&[], &[-2], &[1]]),
        row(&[&[2], &[-3], &[1]]),
    ])?;
    assert!(a.eliminant.is_one() && a.fibers.is_empty());
    Ok(())
}

#[test]
fn matrix_storage_is_charged_before_expansion() {
    let mut limits = Limits::BATCH;
    limits.bytes = 8192;
    let f = vec![Poly::one(); 256];
    assert!(matches!(
        project_y(&[f.clone(), f], &mut Budget::new(limits)),
        Err(math_algebra::Error::Resource(_))
    ));
}

#[test]
fn the_linear_fiber_and_a_multiple_fiber_need_different_equations() -> Test {
    // At t=0 only y=0 survives. At t=1 both y=±1 survive.
    let f = row(&[&[0, -1], &[], &[1]]);
    let g = row(&[&[0, 1, -1], &[-1, 1]]);
    let h = row(&[&[0, -1, 1], &[0, -1, 1]]);
    let tests = [vec![f.clone(), g.clone(), h.clone()], vec![h, g, f]];
    for rows in tests {
        let a = finite(&rows)?;
        assert_eq!(a.eliminant, p(&[0, -1, 1]));
        assert_eq!(a.fibers.len(), 2);
        for v in a.fibers {
            let want = if v.modulus == p(&[0, 1]) {
                row(&[&[], &[1]])
            } else {
                assert_eq!(v.modulus, p(&[-1, 1]));
                row(&[&[-1], &[], &[1]])
            };
            assert_eq!(v.equation, want);
        }
    }
    Ok(())
}

#[test]
fn the_linear_coordinate_can_be_algebraic_and_require_reduction_modulo_a_quartic() -> Test {
    // The t-coordinate is the sum of independent square roots of 2 and 3.
    // 2 t y = t²+1,  y = (11t−t³)/2 modulo t⁴−10t²+1.
    let a = finite(&[
        row(&[&[-3], &[], &[1]]),
        row(&[&[-2, 0, 1], &[0, -2], &[1]]),
    ])?;
    assert_eq!(a.eliminant, p(&[1, 0, -10, 0, 1]));
    assert_eq!(a.fibers.len(), 1);
    let half = Q::ratio(1, 2)?;
    let c = p(&[0, -11, 0, 1]).scale(&half, &mut Budget::default())?;
    assert_eq!(a.fibers[0].equation, [c, Poly::one()]);
    Ok(())
}
