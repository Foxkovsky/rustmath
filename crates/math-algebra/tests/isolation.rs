use math_algebra::{Boundary, Partition, Poly, Q, Result};
use math_kernel::{Budget, Limits};

fn binomial(n: usize, c: Q) -> Poly {
    let mut xs = vec![Q::zero(); n + 1];
    xs[0] = c;
    xs[n] = Q::one();
    Poly::from_coefficients(xs)
}

#[test]
fn dyadic_radius_preserves_both_large_and_tiny_roots() -> Result<()> {
    for (n, k) in [(128, 1025), (32, -95), (8, 321), (24, -1511), (48, -3023)] {
        let b = &mut Budget::new(Limits::INTERACTIVE);
        let c = Q::from(2).pow(k, b)?;
        let p = binomial(n, c.neg());
        let roots = Partition::isolate([&p], b)?.roots;
        assert_eq!(roots.len(), 2);
        for r in &roots {
            assert!(matches!(r, Boundary::Isolated { .. }));
            assert_ne!(p.eval(r.lower(), b)?.sign(), p.eval(r.upper(), b)?.sign());
        }
        assert!(roots[0].upper() < &Q::zero() && roots[1].lower() > &Q::zero());
        let empty = binomial(n, c);
        assert!(Partition::isolate([&empty], b)?.roots.is_empty());
    }
    Ok(())
}

#[test]
fn signed_bisection_keeps_the_rational_midpoint_and_both_neighbors() -> Result<()> {
    let b = &mut Budget::default();
    let x = binomial(1, Q::zero());
    let a = binomial(2, Q::from(-2));
    let p = x.mul(&a, b)?.pow(3, b)?;
    let line = Partition::isolate([&p, &x, &a], b)?;
    assert_eq!(line.basis, x.mul(&a, b)?);
    assert_eq!(line.roots.len(), 3);
    assert_eq!(line.roots[1], Boundary::Exact(Q::zero()));
    assert!(line.roots[0].upper() < &Q::zero() && line.roots[2].lower() > &Q::zero());
    let triple = binomial(3, Q::from(-1));
    let line = Partition::isolate([&triple], b)?;
    assert_eq!(line.roots, [Boundary::Exact(Q::one())]);
    Ok(())
}

#[test]
fn the_reciprocal_grid_is_increasing_on_each_side_of_zero() -> Result<()> {
    use math_algebra::{Enclosure, ExactReal};
    let b = &mut Budget::default();
    let tiny = Q::from(2).pow(-120, b)?;
    let irreducible = binomial(2, tiny);
    for a in [7, -7] {
        let q = Q::ratio(a, 13)?;
        let p = binomial(1, q.neg()).mul(&irreducible, b)?;
        for (lo, hi) in [
            (-1, 1),
            (if a > 0 { 0 } else { -2 }, if a > 0 { 2 } else { 0 }),
        ] {
            let at = ExactReal::isolated(&p, Enclosure::new(lo.into(), hi.into())?, b)?;
            assert_eq!(at.as_rational(), Some(&q));
        }
        let p = p.mul(&binomial(1, Q::zero()), b)?;
        let (lo, hi) = if a > 0 {
            (Q::ratio(1, 3)?, Q::one())
        } else {
            (Q::from(-1), Q::ratio(-1, 3)?)
        };
        let at = ExactReal::isolated(&p, Enclosure::new(lo, hi)?, b)?;
        assert_eq!(at.as_rational(), Some(&q));
        let at = ExactReal::isolated(&p, Enclosure::new(Q::ratio(-1, 3)?, Q::ratio(1, 3)?)?, b)?;
        assert_eq!(at.as_rational(), Some(&Q::zero()));
    }
    Ok(())
}

#[test]
fn repeated_scaled_factors_keep_an_open_gap_between_neighboring_boxes() -> Result<()> {
    let b = &mut Budget::default();
    let step = Q::from(2).pow(-64, b)?;
    let origin = Q::from(2).pow(16, b)?;
    let t = binomial(1, origin.neg());
    let e = step.pow(2, b)?;
    let r = t
        .pow(2, b)?
        .sub(&Poly::constant(e.mul(&Q::from(2), b)?), b)?;
    let none = t.pow(2, b)?.add(&Poly::constant(e), b)?;
    let f = r.pow(2, b)?.mul(&none, b)?.scale(&Q::ratio(-7, 13)?, b)?;
    let mut g = Poly::one();
    for j in -2..=2 {
        let d = step.mul(&Q::from(j), b)?;
        g = g.mul(&t.sub(&Poly::constant(d), b)?, b)?;
    }
    let line = Partition::isolate([&g, &f, &r], b)?;
    assert_eq!(line.roots.len(), 7);
    assert_eq!(line.roots[3], Boundary::Exact(origin));
    for pair in line.roots.windows(2) {
        assert!(pair[0].upper() < pair[1].lower());
    }
    for i in [1, 5] {
        let root = &line.roots[i];
        assert_ne!(
            r.eval(root.lower(), b)?.sign(),
            r.eval(root.upper(), b)?.sign()
        );
    }
    assert_eq!(line, Partition::isolate([&f, &g, &r], b)?);
    Ok(())
}
