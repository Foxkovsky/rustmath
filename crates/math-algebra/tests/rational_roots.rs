use math_algebra::{Boundary, Partition, Poly, Q, Result};
use math_kernel::{Budget, Limits};

fn polynomial(coefficients: &[i64]) -> Poly {
    Poly::from_coefficients(coefficients.iter().copied().map(Q::from).collect())
}

fn with_roots(mut product: Poly, roots: &[Q], b: &mut Budget) -> Result<Poly> {
    for q in roots {
        product = product.mul(&Poly::from_coefficients(vec![q.neg(), Q::one()]), b)?;
    }
    Ok(product)
}

fn check(p: &Poly, mut expected: Vec<Q>, others: usize, b: &mut Budget) -> Result<()> {
    expected.sort();
    expected.dedup();
    let line = Partition::isolate([p], b)?;
    let mut exact = Vec::new();
    for cut in &line.roots {
        match cut {
            Boundary::Exact(q) => {
                assert!(p.eval(q, b)?.is_zero());
                exact.push(q.clone());
            }
            Boundary::Isolated {
                lower,
                upper,
                polynomial,
            } => {
                assert_ne!(
                    polynomial.eval(lower, b)?.sign(),
                    polynomial.eval(upper, b)?.sign()
                );
            }
        }
    }
    assert!(
        line.roots
            .windows(2)
            .all(|pair| pair[0].upper() < pair[1].lower())
    );
    assert_eq!(exact, expected, "{p:?}");
    assert_eq!(line.roots.len(), exact.len() + others);
    Ok(())
}

#[test]
fn extracts_all_linear_factors_from_expanded_input() -> Result<()> {
    for (n, d) in [(7, 3), (-7, 3), (100_003, 71), (37, 1_000_000_007), (11, 1)] {
        let q = Q::ratio(n, d)?;
        let b = &mut Budget::default();
        let p = polynomial(&[-n, d, -n, d]); // (dx-n)(x²+1)
        check(&p, vec![q], 0, b)?;
    }
    Ok(())
}

#[test]
fn rational_scaling_multiplicity_and_other_real_roots() -> Result<()> {
    let roots = vec![
        Q::ratio(2, 5)?,
        Q::ratio(-9, 7)?,
        Q::ratio(2, 5)?,
        Q::zero(),
    ];
    let b = &mut Budget::default();
    let p = with_roots(polynomial(&[-2, 0, 1]), &roots, b)?;
    for scale in [Q::ratio(-43, 11)?, Q::one(), Q::ratio(1, 63)?] {
        check(&p.scale(&scale, b)?, roots.clone(), 2, b)?;
    }
    Ok(())
}

#[test]
fn rational_reconstruction_has_no_machine_integer_conversion() -> Result<()> {
    let b = &mut Budget::new(Limits::BATCH);
    let huge = Q::from(2).pow(88, b)?.add(&Q::from(11), b)?;
    let q = Q::from(-31).div(&huge, b)?;
    let roots = vec![q.clone(), q.mul(&Q::from(2), b)?, q.neg()];
    let poly = with_roots(Poly::one(), &roots, b)?;
    check(&poly, roots, 0, b)
}

#[test]
fn generated_linear_factors_are_recovered_under_permutation_and_repetition() -> Result<()> {
    let mut seed = 0xD6B0_4011u32;
    let mut draw = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        i64::from(seed % 101)
    };
    for i in 0..96 {
        let b = &mut Budget::default();
        let mut roots = Vec::new();
        for _ in 0..=i % 4 {
            roots.push(Q::ratio(draw() - 50, 1 + draw())?);
        }
        let mut poly = with_roots(polynomial(&[1, 0, 1]), &roots, b)?;
        roots.reverse();
        if i % 2 == 0 {
            poly = with_roots(poly, &roots[..1], b)?;
        }
        check(&poly, roots, 0, b)?;
    }
    Ok(())
}

#[test]
fn decomposition_retains_scale_multiplicity_and_order() -> Result<()> {
    let b = &mut Budget::default();
    let roots = vec![
        Q::ratio(1, 2)?,
        Q::ratio(1, 2)?,
        Q::ratio(1, 2)?,
        Q::from(-3),
        Q::from(-3),
        Q::zero(),
        Q::zero(),
    ];
    let residual = polynomial(&[-16, 0, 8]);
    let input = with_roots(residual.clone(), &roots, b)?;
    let result = input.split_rational(b)?;
    assert_eq!(
        result.roots,
        [(Q::from(-3), 2), (Q::zero(), 2), (Q::ratio(1, 2)?, 3)]
    );
    assert_eq!(result.cofactor, residual);
    assert_eq!(with_roots(result.cofactor, &roots, b)?, input);
    assert!(Poly::zero().split_rational(b).is_err());
    let constant = polynomial(&[-17]);
    let factors = constant.split_rational(b)?;
    assert_eq!(factors.cofactor, constant);
    assert!(factors.roots.is_empty());
    assert_eq!(
        Poly::variable().pow(170, b)?.split_rational(b)?.roots,
        [(Q::zero(), 170)]
    );
    Ok(())
}

#[test]
fn no_partial_factor_list_on_exhaustion_or_cancellation() -> Result<()> {
    use math_algebra::Error;
    use math_kernel::Resource;
    let input = polynomial(&[-6, 11, -6, 1]);
    let b = &mut Budget::default();
    let found = input.split_rational(b)?;
    assert_eq!(found.roots.len(), 3);
    let mut short = Budget::new(Limits {
        operations: b.usage().operations - 1,
        ..Limits::default()
    });
    assert_eq!(
        input.split_rational(&mut short),
        Err(Error::Resource(Resource::Operations))
    );
    b.cancellation().cancel();
    assert_eq!(
        input.split_rational(b),
        Err(Error::Resource(Resource::Cancelled))
    );
    Ok(())
}

#[test]
fn square_free_layers_preserve_gaps_sign_and_nonrational_roots() -> Result<()> {
    let b = &mut Budget::default();
    let first = polynomial(&[-1, 0, 0, 1]);
    let second = polynomial(&[-2, 0, 1]);
    let scale = Q::ratio(-9, 49)?;
    let p = first
        .pow(2, b)?
        .mul(&second.pow(6, b)?, b)?
        .scale(&scale, b)?;
    assert_eq!(
        p.square_free_layers(b)?,
        [(first.clone(), 2), (second.clone(), 6)]
    );
    assert!(p.exact_sqrt(b)?.is_none());
    let root = first
        .mul(&second.pow(3, b)?, b)?
        .scale(&Q::ratio(3, 7)?, b)?;
    assert_eq!(p.neg(b)?.exact_sqrt(b)?, Some(root));
    assert!(first.mul(&second, b)?.exact_sqrt(b)?.is_none());
    assert!(second.exact_sqrt(b)?.is_none());
    assert!(polynomial(&[2]).exact_sqrt(b)?.is_none());
    assert!(polynomial(&[4]).square_free_layers(b)?.is_empty());
    assert_eq!(Poly::zero().exact_sqrt(b)?, Some(Poly::zero()));
    assert!(Poly::zero().square_free_layers(b).is_err());
    Ok(())
}
