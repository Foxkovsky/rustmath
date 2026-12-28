//! Polynomial row operations produce identities over the parameter.
//! Specialization at a zero of the scale is deliberately separate.
use math_algebra::{
    Binary, Budget, Fraction, Limits, Poly, Q, ScaledLeft, polynomial_left_inverse,
};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;
fn p(c: &[i64]) -> Poly {
    Poly::from_coefficients(c.iter().copied().map(Q::from).collect())
}
fn f(c: &[i64]) -> Fraction {
    Fraction::polynomial(p(c))
}

fn verify(a: &[Vec<Fraction>], b: &mut Budget) -> Result<ScaledLeft> {
    let inv = polynomial_left_inverse(a, b)?.ok_or("expected full column rank")?;
    let n = a[0].len();
    assert_eq!(inv.rows.len(), n);
    assert_eq!(inv.scale.leading(), Some(&Q::one()));
    let mut g = inv.scale.clone();
    for (i, u) in inv.rows.iter().enumerate() {
        assert_eq!(u.len(), a.len());
        for w in u {
            g = g.gcd(w, b)?;
        }
        for j in 0..n {
            let mut acc = Fraction::constant(Q::zero());
            for (r, row) in a.iter().enumerate() {
                let w = Fraction::polynomial(u[r].clone());
                let term = w.combine(Binary::Multiply, &row[j], b)?;
                acc = acc.combine(Binary::Add, &term, b)?;
            }
            let wanted = if i == j {
                inv.scale.clone()
            } else {
                Poly::zero()
            };
            assert_eq!(acc.numerator(), &wanted);
            assert!(acc.denominator().is_one());
        }
    }
    assert!(g.is_one());
    Ok(inv)
}

#[test]
fn the_singular_line_is_visible_before_dividing_the_solution() -> Result {
    let b = &mut Budget::default();
    let a = vec![vec![f(&[0, 1]), f(&[1])], vec![f(&[1]), f(&[0, 1])]];
    let inv = verify(&a, b)?;
    assert_eq!(inv.scale, p(&[-1, 0, 1]));
    assert_eq!(
        inv.rows,
        vec![vec![p(&[0, 1]), p(&[-1])], vec![p(&[-1]), p(&[0, 1])]]
    );
    Ok(())
}

#[test]
fn a_zero_pivot_needs_a_row_exchange_even_after_the_first_column() -> Result {
    let b = &mut Budget::default();
    let mut a = vec![
        vec![f(&[]), f(&[1, 2]), f(&[0, 0, 1])],
        vec![f(&[0, 1]), f(&[]), f(&[3])],
        vec![f(&[1]), f(&[]), f(&[5])],
    ];
    let scale = verify(&a, b)?.scale;
    for i in [1, 2, 1, 2, 1] {
        a.swap(0, i);
        assert_eq!(verify(&a, b)?.scale, scale);
    }
    Ok(())
}

#[test]
fn all_rows_keep_the_rank_when_a_chosen_minor_vanishes() -> Result {
    let b = &mut Budget::default();
    let a = vec![
        vec![f(&[1]), f(&[2])],
        vec![f(&[0, 1]), f(&[])],
        vec![f(&[-1, 1]), f(&[])],
    ];
    let s = verify(&a, b)?;
    for x in -2..=2 {
        assert!(!s.scale.eval(&Q::from(x), b)?.is_zero());
    }
    let dependent = vec![
        vec![f(&[1]), f(&[2])],
        vec![f(&[0, 1]), f(&[0, 2])],
        vec![f(&[]), f(&[])],
    ];
    assert!(polynomial_left_inverse(&dependent, b)?.is_none());
    Ok(())
}

#[test]
fn clearing_a_row_denominator_does_not_cancel_a_real_exception() -> Result {
    let b = &mut Budget::default();
    let r = f(&[1]).combine(Binary::Divide, &f(&[0, 1]), b)?;
    let a = vec![vec![r, f(&[1])], vec![f(&[2]), f(&[1])]];
    let inv = verify(&a, b)?;
    assert_eq!(inv.scale.eval(&Q::ratio(1, 2)?, b)?, Q::zero());
    assert!(a[0][0].value(&Q::zero(), b)?.is_none());
    Ok(())
}

#[test]
fn strip_the_gram_multiplicity_only_when_the_whole_left_map_permits_it() -> Result {
    let b = &mut Budget::default();
    let a = vec![
        vec![f(&[1]), f(&[])],
        vec![f(&[]), f(&[0, 0, 1])],
        vec![f(&[]), f(&[0, 0, 2])],
    ];
    assert_eq!(verify(&a, b)?.scale, p(&[0, 0, 1]));
    Ok(())
}

#[test]
fn invalid_shapes_and_tight_budgets_are_distinct_from_rank_loss() -> Result {
    let b = &mut Budget::default();
    for bad in [vec![], vec![vec![]], vec![vec![f(&[1])], vec![]]] {
        assert!(polynomial_left_inverse(&bad, b).is_err());
    }
    assert!(polynomial_left_inverse(&[vec![f(&[1]), f(&[])]], b)?.is_none());
    let a = vec![vec![f(&[1]), f(&[1])], vec![f(&[]), f(&[0, 1])]];
    let mut small = Budget::new(Limits {
        operations: 1,
        ..Limits::INTERACTIVE
    });
    assert!(polynomial_left_inverse(&a, &mut small).is_err());
    verify(&a, b)?;
    Ok(())
}

#[test]
fn constant_basis_rows_can_bypass_expensive_redundant_equations() -> Result {
    let a: Vec<_> = (0..4)
        .map(|i| {
            (0..4)
                .map(|j| {
                    let c: Vec<_> = (1..=16)
                        .map(|k| ((i + 2 * k + 3) * (j + 3 * k + 1)) % 19 - 9)
                        .collect();
                    f(&c)
                })
                .collect::<Vec<_>>()
        })
        .chain((0..4).map(|i| (0..4).map(|j| f(&[i64::from(i == j)])).collect()))
        .collect();
    let mut b = Budget::new(Limits {
        operations: 50_000,
        ..Limits::BATCH
    });
    let w = polynomial_left_inverse(&a, &mut b)?.ok_or("identity rows must suffice")?;
    assert!(w.scale.is_one());
    for (i, row) in w.rows.iter().enumerate() {
        for (j, p) in row.iter().enumerate() {
            assert_eq!(p.is_one(), j == i + 4);
            assert_eq!(p.is_zero(), j != i + 4);
        }
    }
    Ok(())
}
