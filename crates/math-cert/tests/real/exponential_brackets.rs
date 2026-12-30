//! Manually supplied levels for exponential inequalities, with no producer.
use super::*;

#[test]
fn the_whole_cell_must_avoid_the_open_power_gap() -> Result {
    // 2^(x^2) > 3/4. The root lies between powers -1 and 0.
    let mut t = vec![
        n("2"),
        x(),
        n("2"),
        apply(Op::Power, &[1, 2]),
        apply(Op::Power, &[0, 3]),
        n("3"),
        n("4"),
        apply(Op::Divide, &[5, 6]),
        apply(Op::Greater, &[4, 7]),
    ];
    let q = query(Goal::Solve, vec![program(t.clone())]);
    // Both x^2 and x^2 + 1 must be covered, including the factor
    // without real zeros. A root list alone does not give the signs.
    let incomplete = with_levels(&["-1/2"], &["0", "1"], &["0"]);
    assert_eq!(run(&q, &incomplete), Err(CertError::CompletenessUnproved));
    let basis = &["0", "1", "0", "1"];
    let w = with_levels(&["-1/2"], basis, &["0"]);
    assert_eq!(signs(&run(&q, &w)?), [State::True; 3]);
    for levels in [&[][..], &["1/2"], &["-1"], &["-1/3"], &["-1/2", "-1/2"]] {
        assert!(run(&q, &with_levels(levels, basis, &["0"])).is_err());
    }
    // With x instead of x^2, cutting at BOTH endpoints still leaves
    // an open cell containing the true threshold.
    t[2] = n("1");
    let q = query(Goal::Solve, vec![program(t)]);
    let w = with_levels(&["-1/2"], &["0", "1", "1"], &["-1", "0"]);
    assert_eq!(run(&q, &w), Err(CertError::TranscendentalSignUnproved));
    Ok(())
}

#[test]
fn one_crossing_does_not_account_for_three_distinct_roots() -> Result {
    // t=2^(-x²) cannot be in (1,2). Both cubics cross there. Only
    // the first has a single positive root, as checked independently.
    let cubic = |a, b, c, d| {
        query(
            Goal::Solve,
            vec![program(vec![
                x(),
                n("2"),
                apply(Op::Power, &[0, 1]),
                apply(Op::Negate, &[2]),
                apply(Op::Power, &[1, 3]),
                n(a),
                apply(Op::Multiply, &[4, 5]),
                n(b),
                apply(Op::Subtract, &[6, 7]),
                apply(Op::Multiply, &[8, 4]),
                n(c),
                apply(Op::Add, &[9, 10]),
                apply(Op::Multiply, &[11, 4]),
                n(d),
                apply(Op::Less, &[12, 13]),
            ])],
        )
    };
    let w = with_scales(&["1"], with_levels(&["1/2"], &["0", "1", "0", "1"], &["0"]));
    // (2t-3)(t^2+1)
    assert_eq!(
        signs(&run(&cubic("2", "3", "2", "3"), &w)?),
        [State::True; 3]
    );
    // (4t-5)(2t-3)(4t-7)
    assert_eq!(
        run(&cubic("32", "144", "214", "105"), &w),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}
