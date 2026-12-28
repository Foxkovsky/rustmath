use math_algebra::{Binary, Boundary, Error, Fraction, Partition, Poly, Q, Result, cover, reduce};
use math_kernel::{Budget, Builder, Limits, Resource, op};

fn p(c: &[i64]) -> Poly {
    Poly::from_coefficients(c.iter().copied().map(Q::from).collect())
}

#[test]
fn decimals_and_powers_never_round_through_binary64() -> Result<()> {
    let mut b = Budget::default();
    let large = Q::decimal("9007199254740993.125", &mut b)?;
    assert_eq!(
        large.sub(&Q::from(9_007_199_254_740_993), &mut b)?,
        Q::ratio(1, 8)?
    );
    assert_eq!(Q::decimal("-0001.20", &mut b)?, Q::ratio(-6, 5)?);
    assert_eq!(Q::ratio(1, -2)?, Q::ratio(-1, 2)?);
    assert_eq!(Q::from(2).pow(-3, &mut b)?, Q::ratio(1, 8)?);
    assert_eq!(Q::from(2).pow(4096, &mut b)?.bits(), 4097);
    assert_eq!(
        Q::from(2).pow(i64::MAX, &mut b),
        Err(Error::Resource(Resource::IntegerBits))
    );
    Ok(())
}

#[test]
fn rational_normalization_preserves_every_original_hole() -> Result<()> {
    let mut b = Budget::default();
    let a = Fraction::polynomial(p(&[-1, 0, 1]));
    let d = Fraction::polynomial(p(&[-1, 1]));
    let f = a.combine(Binary::Divide, &d, &mut b)?;
    assert_eq!(f.numerator(), &p(&[1, 1]));
    assert!(f.denominator().is_one());
    assert_eq!(f.value(&Q::one(), &mut b)?, None);
    assert_eq!(f.value(&Q::from(-1), &mut b)?, Some(Q::zero()));
    let derivative = f.derivative(&mut b)?;
    assert_eq!(derivative.value(&Q::one(), &mut b)?, None);
    assert_eq!(derivative.value(&Q::from(2), &mut b)?, Some(Q::one()));
    let raised = f.pow(0, &mut b)?;
    for x in [-1, 1] {
        assert_eq!(raised.value(&Q::from(x), &mut b)?, None);
    }
    assert_eq!(raised.value(&Q::from(2), &mut b)?, Some(Q::one()));
    Ok(())
}

#[test]
fn nested_division_protects_the_old_denominator_and_new_divisor() -> Result<()> {
    let mut b = Budget::default();
    let n = Fraction::polynomial(p(&[-2, 1]));
    let d = Fraction::polynomial(p(&[1, 1]));
    let inner = n.combine(Binary::Divide, &d, &mut b)?;
    let flipped = inner.pow(-1, &mut b)?;
    assert_eq!(flipped.guards().count(), 2);
    assert_eq!(flipped.value(&Q::from(2), &mut b)?, None);
    assert_eq!(flipped.value(&Q::from(-1), &mut b)?, None);
    assert_eq!(flipped.value(&Q::from(3), &mut b)?, Some(Q::from(4)));
    let nowhere = inner.combine(Binary::Divide, &Fraction::constant(Q::zero()), &mut b)?;
    assert!(nowhere.nowhere());
    assert_eq!(nowhere.pow(0, &mut b)?.value(&Q::one(), &mut b)?, None);
    Ok(())
}

#[test]
fn square_free_union_preserves_isolated_and_repeated_roots() -> Result<()> {
    let mut b = Budget::default();
    let linear = p(&[-1, 1]);
    let quad = p(&[-2, 0, 1]);
    let repeated = quad.pow(2, &mut b)?.mul(&linear.pow(3, &mut b)?, &mut b)?;
    let line = Partition::isolate([&repeated, &quad, &p(&[1, 0, 1]), &Poly::zero()], &mut b)?;
    assert_eq!(line.roots.len(), 3);
    assert_eq!(line.roots[1], Boundary::Exact(Q::one()));
    assert_eq!(line.basis.degree(), Some(5));
    assert!(
        line.roots
            .windows(2)
            .all(|pair| pair[0].upper() < pair[1].lower())
    );
    for index in [0, 2] {
        let cut = &line.roots[index];
        assert_ne!(
            quad.eval(cut.lower(), &mut b)?.sign(),
            quad.eval(cut.upper(), &mut b)?.sign()
        );
        assert!(matches!(cut,Boundary::Isolated{polynomial,..} if polynomial==&quad));
    }
    Ok(())
}

#[test]
fn close_rational_roots_do_not_merge() -> Result<()> {
    let mut b = Budget::default();
    let near = Q::ratio(9_007_199_254_740_993, 9_007_199_254_740_992)?;
    let other = Poly::from_coefficients(vec![near.neg(), Q::one()]);
    let grid = Partition::isolate([&p(&[-1, 1]), &other], &mut b)?;
    assert_eq!(
        grid.roots,
        [Boundary::Exact(Q::one()), Boundary::Exact(near)]
    );
    Ok(())
}

#[test]
fn a_positive_quartic_has_no_real_boundary() -> Result<()> {
    let mut b = Budget::default();
    assert!(
        Partition::isolate([&p(&[1, 1, 1, 0, 1])], &mut b)?
            .roots
            .is_empty()
    );
    assert!(
        Partition::isolate([&Poly::zero(), &Poly::one()], &mut b)?
            .roots
            .is_empty()
    );
    Ok(())
}

#[test]
fn real_comparisons_suggest_all_radical_and_filter_boundaries() -> Result<()> {
    let mut a = Builder::new()?;
    let mut b = Budget::default();
    let x = a.user("x", &mut b)?;
    let two = a.number("2", &mut b)?;
    let argument = a.call(op::ADD, &[x, two], &mut b)?;
    let radical = a.call(op::SQRT, &[argument], &mut b)?;
    let condition = a.call(op::EQ, &[radical, x], &mut b)?;
    let expr = a.freeze(condition)?;
    let grid = cover(&expr, None, &[], "x", &mut b)?;
    let expected = [-2, -1, 0, 2].map(|i| Boundary::Exact(Q::from(i)));
    assert_eq!(grid.roots, expected);
    Ok(())
}

#[test]
fn repeated_division_identities_and_derivative_rule_hold_for_generated_coefficients() -> Result<()>
{
    let mut seed = 0x5ca1_7259u32;
    let mut coeff = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        i64::from(seed % 17) - 8
    };
    for _ in 0..128 {
        let mut b = Budget::default();
        let dividend = p(&[coeff(), coeff(), coeff(), coeff(), coeff(), coeff()]);
        let divisor = p(&[coeff(), coeff(), 1]);
        let (q, r) = dividend.div_rem(&divisor, &mut b)?;
        assert_eq!(q.mul(&divisor, &mut b)?.add(&r, &mut b)?, dividend);
        assert!(r.degree() < divisor.degree());
        let der = dividend.mul(&divisor, &mut b)?.derivative(&mut b)?;
        let first = dividend.derivative(&mut b)?.mul(&divisor, &mut b)?;
        let last = dividend.mul(&divisor.derivative(&mut b)?, &mut b)?;
        assert_eq!(der, first.add(&last, &mut b)?);
    }
    Ok(())
}

#[test]
fn polynomial_degree_is_a_resource_question() -> Result<()> {
    let mut b = Budget::default();
    let x = Poly::variable();
    assert_eq!(x.pow(1500, &mut b)?.degree(), Some(1500));
    let mut b = Budget::new(Limits {
        operations: 200,
        ..Limits::default()
    });
    assert_eq!(
        x.pow(u64::MAX, &mut b),
        Err(Error::Resource(Resource::Operations))
    );
    Ok(())
}

#[test]
fn a_second_symbol_does_not_disappear_before_target_validation() -> Result<()> {
    let mut a = Builder::new()?;
    let mut b = Budget::default();
    let x = a.user("x", &mut b)?;
    let y = a.user("y", &mut b)?;
    let z = a.call(op::SUB, &[y, y], &mut b)?;
    let root = a.call(op::ADD, &[x, z], &mut b)?;
    let expr = a.freeze(root)?;
    assert!(matches!(
        reduce(&expr, "x", &mut b),
        Err(Error::Unsupported(_))
    ));
    Ok(())
}

#[test]
fn signed_rational_roots_agree_with_exact_powers_and_reject_neighbors() -> Result<()> {
    let b = &mut Budget::default();
    for x in [
        Q::ratio(-7, 3)?,
        Q::ratio(2, 5)?,
        Q::decimal("1099511627777.125", b)?,
    ] {
        for n in 1..=31 {
            let value = x.pow(n, b)?;
            let root = value.exact_root(n as u64, b)?;
            assert_eq!(root, Some(if n % 2 == 0 { x.abs() } else { x.clone() }));
        }
    }
    assert_eq!(Q::one().exact_root(0, b)?, None);
    assert_eq!(Q::from(-1).exact_root(u64::MAX, b)?, Some(Q::from(-1)));
    assert_eq!(Q::from(2).exact_root(u64::MAX, b)?, None);
    assert_eq!(Q::from(-16).exact_root(4, b)?, None);
    assert_eq!(Q::ratio(27, 8)?.exact_root(3, b)?, Some(Q::ratio(3, 2)?));
    for n in [26, 28] {
        assert_eq!(Q::ratio(n, 8)?.exact_root(3, b)?, None);
    }
    Ok(())
}

#[test]
fn many_interleaved_quadratics_fit_an_interactive_cover() -> Result<()> {
    let inputs: Vec<_> = (1..=28).map(|k| p(&[-k * k - 1, -k, 1])).collect();
    let line = Partition::isolate(&inputs, &mut Budget::new(Limits::INTERACTIVE))?;
    assert_eq!(line.basis.degree(), Some(56));
    assert_eq!(line.roots.len(), 56);
    assert!(line.roots.windows(2).all(|w| w[0].upper() < w[1].lower()));
    // Both branches move away from the origin with increasing k.
    let mut b = Budget::default();
    for (i, factor) in inputs.iter().enumerate() {
        for cut in [&line.roots[27 - i], &line.roots[28 + i]] {
            let lo = factor.eval(cut.lower(), &mut b)?;
            let hi = factor.eval(cut.upper(), &mut b)?;
            assert!(lo.is_zero() && hi.is_zero() || lo.sign() != hi.sign());
        }
    }
    Ok(())
}
