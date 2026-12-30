//! Constant field elements, selected signs and exact powers.
use super::*;

pub(super) fn quadratic(a: &str, b: &str, d: i64, power: Option<(i64, u32)>) -> QuadraticHint {
    QuadraticHint {
        a: a.into(),
        b: b.into(),
        d,
        power,
    }
}

#[test]
fn surd_exp_rejects_missing_cut_and_negative_base_trap() -> Result {
    use State::{False, True, Undefined};
    // (sqrt(2) + 1)^x + 1 < 2*(sqrt(2) - 1)^x: root at x = 0.
    let p = vec![
        x(),
        n("2"),
        n("1"),
        apply(Op::Sqrt, &[1]),
        apply(Op::Add, &[3, 2]),
        apply(Op::Subtract, &[3, 2]),
        apply(Op::Power, &[4, 0]),
        apply(Op::Add, &[6, 2]),
        apply(Op::Power, &[5, 0]),
        apply(Op::Multiply, &[1, 8]),
        apply(Op::Less, &[7, 9]),
    ];
    let q = query(Goal::Solve, vec![program(p)]);
    let bases = |w: Witness| Witness {
        quadratics: vec![
            quadratic("1", "1", 2, Some((-1, 1))),
            quadratic("1", "1", 2, Some((1, 1))),
        ],
        ..with_scales(&["-1", "1"], w)
    };
    assert_eq!(
        signs(&run(&q, &bases(witness(&["0", "1"], &["0"])))?),
        [True, False, False]
    );
    assert!(run(&q, &bases(witness(&["-1", "1"], &["1"]))).is_err());

    // Negative two-radical base trap: (sqrt(2) - sqrt(3))^x = 1 MUST NEVER square to a valid base!
    // On the strict school real domain (base > 0), every cell is Undefined (never True at x = 0).
    let neg_base = vec![
        x(),
        n("2"),
        n("3"),
        n("1"),
        apply(Op::Sqrt, &[1]),
        apply(Op::Sqrt, &[2]),
        apply(Op::Subtract, &[4, 5]),
        apply(Op::Power, &[6, 0]),
        apply(Op::Equal, &[7, 3]),
    ];
    let q_neg = query(Goal::Solve, vec![program(neg_base)]);
    let mut w = witness(&["0", "1"], &["0"]);
    assert_eq!(signs(&run(&q_neg, &w)?), [Undefined; 3]);
    // The square is correct but the positive square root is not the input.
    w.quadratics.push(quadratic("5", "2", 6, Some((-1, 2))));
    assert_eq!(signs(&run(&q_neg, &w)?), [Undefined; 3]);
    Ok(())
}

#[test]
fn surd_exp_quad_rhs_rejects_missing_norm_cut() -> Result {
    use State::{False, True};
    // (sqrt(2) + 1)^x >= 3 + 2*sqrt(2) => root at x = 2.
    let p = vec![
        x(),
        n("2"),
        n("1"),
        n("3"),
        apply(Op::Sqrt, &[1]),
        apply(Op::Add, &[4, 2]),
        apply(Op::Power, &[5, 0]),
        apply(Op::Multiply, &[1, 4]),
        apply(Op::Add, &[3, 7]),
        apply(Op::GreaterEqual, &[6, 8]),
    ];
    let q = query(Goal::Solve, vec![program(p)]);
    let candidates = |basis: &[&str], points: &[&str]| Witness {
        quadratics: vec![
            quadratic("1", "1", 2, Some((1, 1))),
            quadratic("3", "2", 2, None),
        ],
        ..with_levels(&["-2", "2"], basis, points)
    };
    assert_eq!(
        signs(&run(&q, &candidates(&["-2", "1"], &["2"]))?),
        [False, True, True]
    );
    assert!(run(&q, &candidates(&["-1", "1"], &["1"])).is_err());
    let mut w = candidates(&["-2", "1"], &["2"]);
    // The same field may use a nonsquare radicand with a square factor.
    w.quadratics = vec![
        quadratic("1", "1/2", 8, Some((1, 1))),
        quadratic("3", "1", 8, None),
    ];
    assert_eq!(signs(&run(&q, &w)?), [False, True, True]);
    // Negating the coefficient keeps the square, changing the field keeps
    // the sign. Neither determines the comparison alone.
    for bad in [
        quadratic("3", "-1", 8, None),
        quadratic("3", "1", 7, None),
        quadratic("3", "1", 9, None),
    ] {
        w.quadratics[1] = bad;
        assert!(run(&q, &w).is_err());
    }
    Ok(())
}

#[test]
fn an_excluded_value_cannot_supply_a_constant_base() -> Result {
    // At x=0 the cancelled factor x/x is undefined. Treating the base as
    // 1+sqrt(2) there would give a false solution at the only boundary.
    let p = program(vec![
        x(),
        n("1"),
        n("2"),
        apply(Op::Sqrt, &[2]),
        apply(Op::Add, &[1, 3]),
        apply(Op::Divide, &[0, 0]),
        apply(Op::Multiply, &[4, 5]),
        apply(Op::Power, &[6, 0]),
        apply(Op::Equal, &[7, 1]),
    ]);
    let request = query(Goal::Solve, vec![p]);
    let w = Witness {
        quadratics: vec![quadratic("1", "1", 2, Some((1, 1)))],
        ..witness(&["0", "1"], &["0"])
    };
    let report = run(&request, &w)?;
    assert_eq!(
        signs(&report),
        [State::False, State::Undefined, State::False]
    );
    Ok(())
}

#[test]
fn check_canonical_candidates_before_using_any_of_them() {
    let q = query(
        Goal::Solve,
        vec![program(vec![x(), n("0"), apply(Op::Equal, &[0, 1])])],
    );
    let mut w = witness(&["0", "1"], &["0"]);
    for bad in [
        quadratic("1", "2", -1, None),
        quadratic("1", "2", 0, None),
        quadratic("1", "2", 4, None),
        quadratic("0", "0", 2, None),
        quadratic("1", "0", 1, Some((1, 4))),
        quadratic("-3", "0", 1, Some((1, 2))),
        quadratic("1", "1", 3, Some((0, 1))),
        quadratic("1", "1", 3, Some((i64::MIN, 1))),
        quadratic("2", "-1", 2, Some((1, 1))),
        quadratic("2", "1", 2, Some((1, 3))),
        quadratic("2", "1", 2, Some((2, 2))),
    ] {
        w.quadratics = vec![bad];
        assert_eq!(run(&q, &w), Err(CertError::NonCanonicalWitness));
    }
    w.quadratics = vec![quadratic("3", "2", 2, None); 33];
    assert!(matches!(run(&q, &w), Err(CertError::BudgetExceeded(_))));
}
