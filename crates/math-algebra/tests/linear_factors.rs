//! Factor recovery from coefficient arrays. Expected factors come from
//! independent products and include the whole vertical content.
use math_algebra::{Budget, Error, Limits, LinearFactor, Poly, Q, Result, split_linear_in_y};
use math_kernel::Resource;

fn p(a: &[i64]) -> Poly {
    Poly::from_coefficients(a.iter().copied().map(Q::from).collect())
}

fn root(numerator: Poly, denominator: Poly, multiplicity: usize) -> LinearFactor {
    LinearFactor {
        numerator,
        denominator,
        multiplicity,
    }
}

fn expand(content: Poly, roots: &[LinearFactor], b: &mut Budget) -> Result<Vec<Poly>> {
    let mut f = vec![content];
    for r in roots {
        for _ in 0..r.multiplicity {
            let mut next = vec![Poly::zero(); f.len() + 1];
            for (j, a) in f.iter().enumerate() {
                next[j] = next[j].sub(&a.mul(&r.numerator, b)?, b)?;
                next[j + 1] = next[j + 1].add(&a.mul(&r.denominator, b)?, b)?;
            }
            f = next;
        }
    }
    Ok(f)
}

fn recover(content: Poly, factors: Vec<LinearFactor>) -> Result<()> {
    let f = expand(content.clone(), &factors, &mut Budget::new(Limits::BATCH))?;
    let b = &mut Budget::new(Limits::BATCH);
    let r = split_linear_in_y(&f, b)?.ok_or(Error::Invariant("failed to split"))?;
    assert_eq!(r.content, content);
    assert_eq!(r.factors.len(), factors.len());
    for x in factors {
        assert!(r.factors.contains(&x), "missing {x:?} in {r:?}");
    }
    Ok(())
}

#[test]
fn the_zero_polynomial_and_vertical_lines_have_no_graph_factors() -> Result<()> {
    let b = &mut Budget::default();
    for content in [Poly::zero(), Poly::one(), p(&[-1, 0, 1])] {
        let r = split_linear_in_y(&[content.clone(), Poly::zero()], b)?
            .ok_or(Error::Invariant("missing content"))?;
        assert_eq!(r.content, content);
        assert!(r.factors.is_empty());
    }
    recover(p(&[0, -6, 3]), vec![root(p(&[1, 2]), p(&[1, 0, 1]), 1)])?;
    Ok(())
}

#[test]
fn expanded_rational_branches_can_share_poles_and_multiplicities() -> Result<()> {
    let x = Poly::variable();
    recover(
        p(&[-2, 0, 2]),
        vec![
            root(Poly::one(), x.clone(), 1),
            root(p(&[-2, -1]), x.clone(), 2),
            root(x, Poly::one(), 1),
            root(Poly::zero(), Poly::one(), 2),
        ],
    )?;
    recover(
        p(&[0, 0, -1]),
        vec![
            root(Poly::constant(Q::ratio(-1, 3)?), p(&[0, -1, 1]), 1),
            root(p(&[0, 0, 0, 3]), p(&[-1, 1]), 1),
        ],
    )
}

#[test]
fn high_contact_and_repeated_roots_are_different() -> Result<()> {
    let mut a = vec![0; 10];
    a[0] = 1;
    a[1] = -3;
    a[9] = 1;
    let c = p(&a);
    a[9] = -1;
    recover(
        p(&[-1]),
        vec![
            root(c, Poly::one(), 2),
            root(p(&a), Poly::one(), 1),
            root(p(&[1, -3]), Poly::one(), 1),
        ],
    )
}

#[test]
fn a_rational_specialization_or_a_single_rational_factor_is_insufficient() -> Result<()> {
    let b = &mut Budget::default();
    for f in [
        vec![p(&[-2]), p(&[]), Poly::one()],
        vec![p(&[0, -1]), p(&[]), Poly::one()],
        vec![p(&[-1, -1]), p(&[]), Poly::one()],
        vec![p(&[1, 0, 1]), p(&[-1, 0, -1]), p(&[-1]), Poly::one()],
        vec![p(&[-1, -1]), p(&[]), p(&[]), Poly::one()],
        vec![p(&[]), p(&[0, 0, 2]), p(&[]), Poly::one()],
    ] {
        assert_eq!(split_linear_in_y(&f, b)?, None, "{f:?}");
    }
    Ok(())
}

#[test]
fn shared_budget_covers_degree_and_coefficient_growth() {
    let mut b = Budget::new(Limits {
        operations: 12,
        ..Limits::BATCH
    });
    let f = vec![Poly::one(); 800];
    assert_eq!(
        split_linear_in_y(&f, &mut b),
        Err(Error::Resource(Resource::Operations))
    );
    let mut b = Budget::new(Limits {
        bytes: 64,
        ..Limits::BATCH
    });
    assert_eq!(
        split_linear_in_y(&f, &mut b),
        Err(Error::Resource(Resource::Memory))
    );
}

#[test]
fn vertical_content_does_not_inflate_the_series_order() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let common = Poly::variable().pow(120, b)?;
    let f = expand(
        common.clone(),
        &[
            root(Poly::one(), Poly::one(), 1),
            root(p(&[-2, 1]), Poly::one(), 1),
            root(Poly::zero(), Poly::one(), 1),
        ],
        b,
    )?;
    let budget = &mut Budget::default();
    let r = split_linear_in_y(&f, budget)?.ok_or(Error::Invariant("no decomposition"))?;
    assert_eq!(r.content, common);
    assert_eq!(r.factors.len(), 3);
    assert!(budget.usage().operations < 40_000, "{:?}", budget.usage());
    Ok(())
}

#[test]
fn interpolation_preserves_canceled_holes_and_zero_samples() -> Result<()> {
    use math_algebra::{Binary, Fraction, split_samples};
    let b = &mut Budget::default();
    let x = Fraction::polynomial(Poly::variable());
    let hole = Fraction::polynomial(p(&[-1, 1]));
    let scale = hole
        .combine(Binary::Divide, &hole, b)?
        .combine(Binary::Divide, &x, b)?;
    // F=(y-x)^3*y/x, originally undefined at both 0 and 1.
    let mut values = Vec::new();
    for k in 0..=6 {
        let v = Fraction::constant(Q::from(k));
        let z = v.combine(Binary::Subtract, &x, b)?.pow(3, b)?;
        values.push(
            z.combine(Binary::Multiply, &v, b)?
                .combine(Binary::Multiply, &scale, b)?,
        );
    }
    let product = split_samples(&values, b)?.ok_or(Error::Invariant("no interpolation"))?;
    assert_eq!(product.factors.len(), 2);
    assert!(
        product
            .factors
            .contains(&root(Poly::variable(), Poly::one(), 3))
    );
    assert!(
        product
            .factors
            .contains(&root(Poly::zero(), Poly::one(), 1))
    );
    assert_eq!(product.coefficient.value(&Q::zero(), b)?, None);
    assert_eq!(product.coefficient.value(&Q::one(), b)?, None);
    assert_eq!(
        product.coefficient.value(&Q::from(2), b)?,
        Some(Q::ratio(1, 2)?)
    );
    Ok(())
}
