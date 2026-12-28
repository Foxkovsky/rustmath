//! Specializations at algebraic parameters, including reducible loci.
use math_algebra::{Budget, Limits, Poly, PolynomialFiber, Q, polynomial_fibers};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

fn p(terms: &[i64]) -> Poly {
    Poly::from_coefficients(terms.iter().copied().map(Q::from).collect())
}
fn at<'a>(fibers: &'a [PolynomialFiber], factor: &Poly) -> Option<&'a PolynomialFiber> {
    fibers.iter().find(|f| f.modulus == *factor)
}

#[test]
fn different_variables_become_free_on_quadratic_and_cubic_components() -> Result {
    let b = &mut Budget::default();
    let q = p(&[-2, 0, 1]);
    let r = p(&[-2, 0, 0, 1]);
    let f = q.pow(3, b)?.mul(&r.pow(2, b)?, b)?;
    let a = vec![
        vec![q.clone(), Poly::zero(), q.mul(&Poly::variable(), b)?],
        vec![Poly::zero(), r.clone(), r.clone()],
    ];
    let fibers = polynomial_fibers(&a, 2, &f, b)?;
    assert_eq!(fibers.len(), 2);
    let at_q = at(&fibers, &q).ok_or("lost quadratic")?;
    let at_r = at(&fibers, &r).ok_or("lost cubic")?;
    assert_eq!(at_q.pivots, [1]);
    assert_eq!(at_r.pivots, [0]);
    assert_eq!(at_q.rows[0], [Poly::zero(), Poly::one(), Poly::one()]);
    assert_eq!(at_r.rows[0], [Poly::one(), Poly::zero(), Poly::variable()]);
    assert!(fibers.iter().all(|c| c.consistent == [true]));
    Ok(())
}

#[test]
fn the_denominator_can_be_a_unit_only_on_part_of_the_locus() -> Result {
    let b = &mut Budget::default();
    let q = p(&[-2, 0, 1]);
    let r = p(&[1, 1]);
    let a = vec![vec![r.clone(), Poly::one(), q.clone()]];
    let fibers = polynomial_fibers(&a, 1, &q.mul(&r, b)?, b)?;
    let at_q = at(&fibers, &q).ok_or("missing invertible component")?;
    assert_eq!(at_q.pivots, [0]);
    // (t+1)(t-1)=1 at either zero of t²−2.
    assert_eq!(at_q.rows[0], [Poly::one(), p(&[-1, 1]), Poly::zero()]);
    assert_eq!(at_q.consistent, [true, true]);
    let at_r = at(&fibers, &r).ok_or("missing pole")?;
    assert!(at_r.pivots.is_empty());
    assert_eq!(at_r.consistent, [false, false]);
    Ok(())
}

#[test]
fn simultaneous_residuals_can_split_a_constant_rank_stratum() -> Result {
    let b = &mut Budget::default();
    let q = p(&[-2, 0, 1]);
    let r = p(&[-2, 0, 0, 1]);
    let f = q.mul(&r, b)?;
    let a = vec![
        vec![p(&[1]), p(&[0, 1]), p(&[1]), p(&[1])],
        vec![p(&[]), p(&[]), q.clone(), q.clone()],
        vec![p(&[]), p(&[]), Poly::zero(), r.clone()],
    ];
    let fibers = polynomial_fibers(&a, 2, &f, b)?;
    assert_eq!(
        at(&fibers, &q).ok_or("quadratic")?.consistent,
        [true, false]
    );
    assert_eq!(at(&fibers, &r).ok_or("cubic")?.consistent, [false, false]);
    assert!(fibers.iter().all(|c| c.pivots == [0]));
    Ok(())
}

#[test]
fn prefer_a_unit_pivot_and_keep_a_reducible_modulus_together() -> Result {
    let b = &mut Budget::default();
    let q = p(&[-2, 0, 1]);
    let f = q.mul(&p(&[0, 1]), b)?;
    let a = vec![vec![q.clone(), q.neg(b)?], vec![p(&[1]), p(&[-1])]];
    let fibers = polynomial_fibers(&a, 2, &f, b)?;
    assert_eq!(fibers.len(), 1);
    assert_eq!(fibers[0].modulus, f);
    assert_eq!(fibers[0].rows[0], [p(&[1]), p(&[-1])]);
    assert!(fibers[0].consistent.is_empty());
    Ok(())
}

#[test]
fn no_finite_locus_or_inadequate_budget_cannot_yield_an_answer() -> Result {
    let b = &mut Budget::default();
    let a = vec![vec![p(&[1, 1])]];
    assert!(polynomial_fibers(&a, 1, &Poly::zero(), b).is_err());
    assert!(polynomial_fibers(&a, 1, &Poly::one(), b)?.is_empty());
    assert!(polynomial_fibers(&a, 2, &Poly::variable(), b).is_err());
    let mut tiny = Budget::new(Limits {
        operations: 12,
        ..Limits::INTERACTIVE
    });
    assert!(polynomial_fibers(&a, 1, &p(&[-1, 0, 0, 0, 1]), &mut tiny).is_err());
    Ok(())
}
