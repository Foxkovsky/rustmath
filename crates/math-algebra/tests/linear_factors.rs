//! Factor recovery from coefficient arrays. Expected factors come from
//! independent products and include the whole vertical content.
use math_algebra::{
    Budget, Error, Limits, LinearFactor, Poly, Q, Result, extract_linear_in_y, split_linear_in_y,
};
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
    multiply(vec![content], roots, b)
}

fn multiply(mut f: Vec<Poly>, roots: &[LinearFactor], b: &mut Budget) -> Result<Vec<Poly>> {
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

fn partial(mut residual: Vec<Poly>, factors: &[LinearFactor]) -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let mut f = multiply(residual.clone(), factors, b)?;
    f.extend([Poly::zero(), Poly::zero()]);
    while residual.last().is_some_and(Poly::is_zero) {
        residual.pop();
    }
    let parts = extract_linear_in_y(&f, b)?;
    assert_eq!(parts.residual, residual);
    assert_eq!(parts.factors.len(), factors.len());
    for r in factors {
        assert!(parts.factors.contains(r), "missing {r:?} in {parts:?}");
    }
    assert_eq!(split_linear_in_y(&f, b)?.is_some(), residual.len() <= 1);
    Ok(())
}

#[test]
fn branches_with_fractional_or_irrational_coefficients_stay_in_the_residual() -> Result<()> {
    let x = Poly::variable();
    // In y(y²-x) all three roots coalesce at zero. Only one survives
    // the first Taylor substitution y=x z.
    for a in [p(&[0, -1]), p(&[0, 0, -2]), p(&[-2])] {
        let residual = vec![a, Poly::zero(), Poly::one()];
        partial(residual.clone(), &[root(Poly::zero(), Poly::one(), 1)])?;
        partial(residual, &[root(x.clone(), Poly::one(), 2)])?;
    }
    partial(vec![Poly::zero()], &[])?;
    partial(vec![p(&[-3, 1])], &[])?;
    Ok(())
}

#[test]
fn a_rational_jet_can_overestimate_multiplicity_or_suggest_a_spurious_factor() -> Result<()> {
    // At x=0 the local branches of y²−(1+x^m) have rational jets
    // through every order. The only global graph is the planted one.
    for m in 1..=6 {
        let mut d = vec![0; m + 1];
        d[0] = -1;
        d[m] = -1;
        let residual = vec![p(&d), Poly::zero(), Poly::one()];
        partial(residual.clone(), &[])?;
        partial(residual, &[root(Poly::one(), Poly::one(), 2)])?;
    }
    // The local solution of y³+y=x agrees with y=x through degree
    // two in x. The candidate y=x occurs twice, but divides only once.
    partial(
        vec![p(&[0, -1]), Poly::one(), Poly::zero(), Poly::one()],
        &[root(Poly::variable(), Poly::one(), 1)],
    )?;
    // The primitive leading coefficient has two zeros before the center.
    let c = p(&[0, 0, -5, 5]);
    let b = &mut Budget::default();
    let residual = vec![p(&[-1, -1]).mul(&c, b)?, Poly::zero(), c];
    partial(residual, &[root(p(&[1, 2]), p(&[0, -1, 1]), 2)])
}

#[test]
fn a_failed_division_cannot_damage_a_later_exact_factor() -> Result<()> {
    // At the last Taylor order, ±sqrt(1+x) still yield two candidates.
    // The failed candidate with a negative constant precedes y=2.
    partial(
        vec![p(&[-1, -1]), Poly::zero(), Poly::one()],
        &[root(p(&[2]), Poly::one(), 1)],
    )?;
    let b = &mut Budget::new(Limits::BATCH);
    let x = Poly::variable();
    partial(
        vec![Poly::one()],
        &[
            root(Poly::zero(), Poly::one(), 1),
            root(x.pow(14, b)?, Poly::one(), 1),
        ],
    )
}

#[test]
fn the_partial_search_reports_exhaustion_instead_of_a_truncated_factor_list() -> Result<()> {
    let x = Poly::variable();
    let f = vec![p(&[-257]), x, Poly::zero(), Poly::one()];
    let mut b = Budget::new(Limits {
        integer_bits: 8,
        ..Limits::BATCH
    });
    assert_eq!(
        extract_linear_in_y(&f, &mut b),
        Err(Error::Resource(Resource::IntegerBits))
    );
    let f = vec![Poly::zero(), p(&[-1, -1]), Poly::zero(), Poly::one()];
    let mut b = Budget::new(Limits::BATCH);
    let r = extract_linear_in_y(&f, &mut b)?;
    assert_eq!(r.factors.len(), 1);
    let mut limited = Budget::new(Limits {
        operations: b.usage().operations - 1,
        ..Limits::BATCH
    });
    assert_eq!(
        extract_linear_in_y(&f, &mut limited),
        Err(Error::Resource(Resource::Operations))
    );
    Ok(())
}

#[test]
fn the_two_orientations_have_a_single_vertical_content() -> Result<()> {
    use math_algebra::split_graphs;
    let x = Poly::variable();
    for c in [
        p(&[-3]),
        p(&[1, 0, 1]),
        p(&[-12, 12, -3]),
        p(&[0, 0, 0, -4]),
    ] {
        let b = &mut Budget::new(Limits::BATCH);
        // F=C(x)(xy−1)²(y−x²)((y²+1)x−(y−1)).
        let direct = [
            root(Poly::one(), x.clone(), 2),
            root(p(&[0, 0, 1]), Poly::one(), 1),
        ];
        let g = vec![p(&[1, 1]).mul(&c, b)?, c.neg(b)?, x.mul(&c, b)?];
        let f = multiply(g, &direct, b)?;
        let mixed = split_graphs(&f, b)?.ok_or(Error::Invariant("no mixed split"))?;
        assert_eq!(mixed.coefficient, c);
        assert!(direct.into_iter().all(|r| mixed.factors.contains(&r)));
        assert_eq!(mixed.factors.len(), 2);
        assert_eq!(mixed.reverse, vec![root(p(&[-1, 1]), p(&[1, 0, 1]), 1)]);
    }
    Ok(())
}

#[test]
fn a_reverse_split_must_preserve_multiplicity_and_any_residual() -> Result<()> {
    use math_algebra::split_graphs;
    let mut budget = Budget::new(Limits::BATCH);
    let b = &mut budget;
    let (x, o, z) = (Poly::variable(), Poly::one(), Poly::zero());
    let f = [
        x.mul(&x, b)?,
        z.clone(),
        x.scale(&Q::from(-2), b)?,
        z.clone(),
        o.clone(),
    ];
    let m = split_graphs(&f, b)?.ok_or(Error::Invariant("missing square"))?;
    assert_eq!(m.reverse, vec![root(p(&[0, 0, 1]), Poly::one(), 2)]);
    assert!(m.factors.is_empty() && m.coefficient.is_one());
    // (y²−2)(x−y²) has two extra real horizontal lines.
    let g = [
        x.scale(&Q::from(-2), b)?,
        z.clone(),
        p(&[2, 1]),
        z.clone(),
        p(&[-1]),
    ];
    for input in [&g[..], &[p(&[1, 0, 1]), z, o]] {
        assert_eq!(split_graphs(input, b)?, None);
    }
    Ok(())
}
