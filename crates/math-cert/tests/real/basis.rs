//! Independent coverage and square-free factor checks.
use super::*;

#[test]
fn overlapping_box_factors_keep_the_entire_residual_in_the_count() -> Result {
    let q = query(
        Goal::Sign,
        vec![program(vec![
            x(),
            n("2"),
            apply(Op::Power, &[0, 1]),
            apply(Op::Subtract, &[2, 1]),
        ])],
    );
    // (x²-2)(x²-3)(x²+1). The box definitions share x²+1.
    let mut w = witness(&["6", "0", "1", "0", "-4", "0", "1"], &[]);
    let a = &["-3", "0", "-2", "0", "1"];
    let b = &["-2", "0", "-1", "0", "1"];
    w.points = vec![
        bracket("-2", "-3/2", a),
        bracket("-29/20", "-7/5", b),
        bracket("7/5", "29/20", b),
        bracket("3/2", "2", a),
    ];
    run(&q, &w)?;
    // Multiplication by x-9 leaves the four boxes valid but incomplete.
    let mut missing = witness(&["-54", "6", "-9", "1", "36", "-4", "-9", "1"], &[]);
    missing.points = w.points;
    assert_eq!(run(&q, &missing), Err(CertError::CompletenessUnproved));

    // (x²-2)(x²+1)². Each counted block alone is square-free.
    let mut repeated = witness(&["-2", "0", "-3", "0", "0", "0", "1"], &[]);
    repeated.points = vec![bracket("-2", "-1", b), bracket("1", "2", b)];
    assert_eq!(run(&q, &repeated), Err(CertError::NonCanonicalWitness));
    Ok(())
}

#[test]
fn skipping_a_counting_hint_still_checks_the_root_it_names() -> Result {
    let q = query(Goal::Sign, vec![program(vec![n("1")])]);
    let mut wrong = witness(&["-1", "1"], &[]);
    wrong.points.push(bracket("0", "3", &["-2", "1"]));
    assert_eq!(run(&q, &wrong), Err(CertError::CompletenessUnproved));

    let p = &["0", "2", "-3", "1"];
    let mut crowded = witness(p, &[]);
    crowded.points.push(bracket("-1", "3", p));
    assert_eq!(run(&q, &crowded), Err(CertError::CompletenessUnproved));

    let square = witness(&["1", "0", "2", "0", "1"], &[]);
    assert_eq!(run(&q, &square), Err(CertError::NonCanonicalWitness));

    let u = &["-2", "0", "-1", "0", "1"];
    let mut whole = witness(u, &[]);
    whole.points = vec![bracket("-2", "-1", u), bracket("1", "2", u)];
    run(&q, &whole)?;
    Ok(())
}
