//! Direct independent replay tests for `SameBase` rational functions of fractional powers.
use super::*;

pub(super) fn with_image(
    mut w: Witness,
    index: u32,
    source: &[&str],
    image: &[&str],
    separators: &[&str],
) -> Witness {
    let strings = |v: &[&str]| v.iter().map(|s| s.to_string()).collect();
    w.power_images.push(PowerImage {
        index,
        source: strings(source),
        image: strings(image),
        separators: strings(separators),
    });
    w
}

fn pow(base: u32, p: &str, q: &str, terms: &mut Vec<Term>) -> u32 {
    let np = terms.len() as u32;
    terms.push(n(p));
    let nq = terms.len() as u32;
    terms.push(n(q));
    let frac = terms.len() as u32;
    terms.push(apply(Op::Divide, &[np, nq]));
    let out = terms.len() as u32;
    terms.push(apply(Op::Power, &[base, frac]));
    out
}

fn mixed_query() -> Request {
    let mut t = vec![x()];
    let p2 = pow(0, "1", "2", &mut t);
    let p3 = pow(0, "1", "3", &mut t);
    let sum = t.len() as u32;
    t.push(apply(Op::Add, &[p2, p3]));
    let two = t.len() as u32;
    t.push(n("2"));
    t.push(apply(Op::Equal, &[sum, two]));
    query(Goal::Solve, vec![program(t)])
}

#[test]
fn same_base_mixed_roots_require_eliminant_in_basis_and_reject_tampering() -> Result {
    // x^(1/2) + x^(1/3) = 2 => unique root x = 1 on [0, inf).
    let q = mixed_query();

    // Eliminant of u^3 + u^2 - 2 for u^6 = x is (x - 1)(x^2 + 64); basis = x(x - 1)(x^2 + 64).
    let projected = |p: &[&str], roots: &[&str]| {
        with_image(
            witness(p, roots),
            6,
            &["-2", "0", "1", "1"],
            &["-64", "64", "-1", "1"],
            &[],
        )
    };
    let valid = projected(&["0", "-64", "64", "-1", "1"], &["0", "1"]);
    assert_eq!(
        run(&q, &witness(&["0", "-64", "64", "-1", "1"], &["0", "1"])),
        Err(CertError::CompletenessUnproved)
    );
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q, &valid)?),
        [Undefined, False, False, True, False]
    );
    let mut duplicate = valid.clone();
    duplicate
        .power_images
        .extend(valid.power_images.iter().cloned());
    assert_eq!(run(&q, &duplicate), Err(CertError::NonCanonicalWitness));
    // The true image has degree 3, but M(t^6) has degree 18.
    let mut limits = Limits::default();
    limits.arithmetic.max_degree = 17;
    assert_eq!(
        replay(&q, &valid, limits),
        Err(CertError::BudgetExceeded("polynomial_degree"))
    );
    // Omitting the non-real eliminant factor (x^2 + 64) must fail completeness.
    assert_eq!(
        run(&q, &projected(&["0", "-1", "1"], &["0", "1"])),
        Err(CertError::CompletenessUnproved)
    );
    // Dropping root x = 1 from basis must be rejected.
    assert_eq!(
        run(&q, &projected(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    // Dropping x = 0 from basis must be rejected.
    assert_eq!(
        run(&q, &projected(&["-64", "64", "-1", "1"], &["1"])),
        Err(CertError::CompletenessUnproved)
    );
    // Tampering a cell verdict in a certificate must be rejected by verify.
    let mut cert = proof(q.clone(), valid)?;
    cert.version = 2;
    assert_eq!(
        verify(&q, &cert, Limits::default()),
        Err(CertError::UnsupportedVersion(2))
    );
    cert.version = VERSION;
    cert.report.cells[3].left = False;
    assert_eq!(
        verify(&q, &cert, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );
    Ok(())
}

#[test]
fn spurious_eliminant_root_and_even_multiplicity_are_distinguished() -> Result {
    // x^(2/3) + x^(1/3) + 1 = 0 has M(y) = (y-1)^2 (spurious root y=1) but NO real root.
    let mut t = vec![x()];
    let p23 = pow(0, "2", "3", &mut t);
    let p13 = pow(0, "1", "3", &mut t);
    let s1 = t.len() as u32;
    t.push(apply(Op::Add, &[p23, p13]));
    let one = t.len() as u32;
    t.push(n("1"));
    let s2 = t.len() as u32;
    t.push(apply(Op::Add, &[s1, one]));
    let zero = t.len() as u32;
    t.push(n("0"));
    t.push(apply(Op::Equal, &[s2, zero]));
    let q = query(Goal::Solve, vec![program(t)]);
    // Even with only x = 0 in basis (since P(u) = u^2+u+1 has no positive roots and u^2-u+1 has no positive roots),
    // every cell must be False.
    let w = witness(&["0", "1"], &["0"]);
    assert!(signs(&run(&q, &w)?).into_iter().all(|s| s == State::False));

    // (x^(1/3) - 1)^2 = 0 has an even-multiplicity tangent root at x = 1.
    let mut e = vec![x()];
    let cbrt = pow(0, "1", "3", &mut e);
    let one = e.len() as u32;
    e.push(n("1"));
    let diff = e.len() as u32;
    e.push(apply(Op::Subtract, &[cbrt, one]));
    let two = e.len() as u32;
    e.push(n("2"));
    let sq = e.len() as u32;
    e.push(apply(Op::Power, &[diff, two]));
    let zero = e.len() as u32;
    e.push(n("0"));
    e.push(apply(Op::Equal, &[sq, zero]));
    let qe = query(Goal::Solve, vec![program(e)]);
    let we = with_image(
        witness(&["0", "-1", "1"], &["0", "1"]),
        3,
        &["-1", "1"],
        &["-1", "1"],
        &[],
    );
    assert_eq!(
        signs(&run(&qe, &we)?),
        [
            State::False,
            State::False,
            State::False,
            State::True,
            State::False
        ]
    );
    Ok(())
}

#[test]
fn cancelled_same_base_hole_and_constant_irrational_root_replay_exactly() -> Result {
    // (x^(1/3) - 1) / (x^(1/3) - 1) = 1 is Undefined at x = 1.
    let mut t = vec![x()];
    let cbrt = pow(0, "1", "3", &mut t);
    let one = t.len() as u32;
    t.push(n("1"));
    let diff = t.len() as u32;
    t.push(apply(Op::Subtract, &[cbrt, one]));
    let quot = t.len() as u32;
    t.push(apply(Op::Divide, &[diff, diff]));
    t.push(apply(Op::Equal, &[quot, one]));
    let q = query(Goal::Solve, vec![program(t)]);
    let w = with_image(
        witness(&["0", "-1", "1"], &["0", "1"]),
        3,
        &["-1", "1"],
        &["-1", "1"],
        &[],
    );
    assert_eq!(
        signs(&run(&q, &w)?),
        [
            State::True,
            State::True,
            State::True,
            State::Undefined,
            State::True
        ]
    );
    // Constant base irrational root: 2^(1/3) + 2^(1/3) = 2 * 2^(1/3) -> True everywhere.
    let mut c = vec![n("2")];
    let c1 = pow(0, "1", "3", &mut c);
    let lhs = c.len() as u32;
    c.push(apply(Op::Add, &[c1, c1]));
    let rhs = c.len() as u32;
    c.push(apply(Op::Multiply, &[0, c1]));
    c.push(apply(Op::Equal, &[lhs, rhs]));
    let qc = query(Goal::Solve, vec![program(c)]);
    assert_eq!(signs(&run(&qc, &witness(&["1"], &[]))?), [State::True]);
    Ok(())
}

#[test]
fn huge_fractional_power_denominator_never_panics_in_replay() {
    // (x^(1/4) * x^(3/4))^(1/1073741825) = 1 must decline cleanly without u32::lcm overflow.
    let mut t = vec![x()];
    let p1 = pow(0, "1", "4", &mut t);
    let p2 = pow(0, "3", "4", &mut t);
    let prod = t.len() as u32;
    t.push(apply(Op::Multiply, &[p1, p2]));
    let big = pow(prod, "1", "1073741825", &mut t);
    let one = t.len() as u32;
    t.push(n("1"));
    t.push(apply(Op::Equal, &[big, one]));
    let q = query(Goal::Solve, vec![program(t)]);
    let w = witness(&["0", "-1", "1"], &["0", "1"]);
    assert_eq!(run(&q, &w), Err(CertError::UnsupportedOperator));

    // Direct power on a SameBase monomial with huge denominator.
    let mut t2 = vec![x()];
    let q1 = pow(0, "1", "4", &mut t2);
    let q2 = pow(q1, "1", "1073741825", &mut t2);
    let one2 = t2.len() as u32;
    t2.push(n("1"));
    t2.push(apply(Op::Equal, &[q2, one2]));
    let q_direct = query(Goal::Solve, vec![program(t2)]);
    assert_eq!(
        run(&q_direct, &w),
        Err(CertError::BudgetExceeded("exponent"))
    );
}

#[test]
fn unused_evidence_is_checked_and_charged() -> Result {
    let q = query(
        Goal::Solve,
        vec![program(vec![x(), n("0"), apply(Op::Greater, &[0, 1])])],
    );
    let plain = witness(&["0", "1"], &["0"]);
    let identity = with_image(
        plain.clone(),
        1,
        &["2", "-3", "1"],
        &["2", "-3", "1"],
        &["3/2"],
    );
    assert_eq!(run(&q, &plain)?, run(&q, &identity)?);
    let mut extra = with_image(
        plain.clone(),
        2,
        &["2", "-3", "1"],
        &["4", "-5", "1"],
        &["3/2"],
    );
    let work = |w: &Witness| -> Result<u64> {
        let mut used = 0;
        replay_with(&q, w, Limits::default(), &mut |ops, _| {
            used += ops;
            Ok(())
        })?;
        Ok(used)
    };
    let limit = work(&plain)?;
    assert!(work(&extra)? > limit);
    let limited = Limits {
        operations: limit,
        ..Limits::default()
    };
    assert_eq!(
        replay(&q, &extra, limited),
        Err(CertError::BudgetExceeded("operations"))
    );
    extra.power_images[0].separators[0] = "6/4".into();
    assert_eq!(run(&q, &extra), Err(CertError::NonCanonicalRational));
    extra.power_images[0].separators.clear();
    assert!(run(&q, &extra).is_err());
    Ok(())
}

#[test]
fn compressed_boundary_requires_an_exact_root_of_the_claimed_constant() -> Result {
    let q = |c| {
        query(
            Goal::Solve,
            vec![program(vec![
                x(),
                n("7"),
                n("20"),
                apply(Op::Divide, &[1, 2]),
                apply(Op::Power, &[0, 3]),
                n(c),
                apply(Op::Equal, &[4, 5]),
            ])],
        )
    };
    let w = witness(&["0", "-1048576", "1"], &["0", "1048576"]);
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q("128"), &w)?),
        [Undefined, False, False, True, False]
    );
    assert!(run(&q("127"), &w).is_err());
    assert!(run(&q("129"), &w).is_err());
    Ok(())
}

#[test]
fn comparing_huge_powers_requires_the_base_identity_and_both_unit_levels() -> Result {
    let claim = |coefficient| {
        query(
            Goal::Solve,
            vec![program(vec![
                x(),
                n("2000000014"),
                n("3"),
                apply(Op::Divide, &[1, 2]),
                apply(Op::Power, &[0, 3]),
                n("2000000018"),
                n("5"),
                apply(Op::Divide, &[5, 6]),
                n(coefficient),
                apply(Op::Negate, &[8]),
                apply(Op::Multiply, &[0, 9]),
                apply(Op::Power, &[10, 7]),
                apply(Op::Equal, &[4, 11]),
            ])],
        )
    };
    let w = witness(&["0", "-1", "0", "1"], &["-1", "0", "1"]);
    use State::{False, True};
    assert_eq!(
        signs(&run(&claim("1"), &w)?),
        [False, True, False, True, False, True, False]
    );
    assert!(run(&claim("2"), &w).is_err());
    assert!(run(&claim("1"), &witness(&["0", "-1", "1"], &["0", "1"])).is_err());
    assert!(run(&claim("1"), &witness(&["0", "1", "1"], &["-1", "0"])).is_err());
    Ok(())
}
