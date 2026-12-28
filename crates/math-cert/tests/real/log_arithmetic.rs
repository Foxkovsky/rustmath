//! Direct independent replay tests for logarithmic rational functions,
//! commensurate-base sums, nested logarithmic towers, and fail-closed guards.
use super::*;

#[test]
fn nested_logarithm_regression_rejects_omitted_boundaries_and_tampering() -> Result {
    // log_2(log_{4/3}(log_2(x))) < 0  <=>  x in (2, cbrt(16)), domain (2, inf).
    let mut t = vec![x(), n("2"), n("4"), n("3")];
    let four_thirds = t.len() as u32;
    t.push(apply(Op::Divide, &[2, 3]));
    let l1 = t.len() as u32;
    t.push(apply(Op::Log, &[1, 0]));
    let l2 = t.len() as u32;
    t.push(apply(Op::Log, &[four_thirds, l1]));
    let l3 = t.len() as u32;
    t.push(apply(Op::Log, &[1, l2]));
    let zero = t.len() as u32;
    t.push(n("0"));
    t.push(apply(Op::Less, &[l3, zero]));
    let q = query(Goal::Solve, vec![program(t)]);

    // Basis = x(x - 1)(x - 2)(x^3 - 16) = x^6 - 3x^5 + 2x^4 - 16x^3 + 48x^2 - 32x.
    let mut valid = witness(&["0", "-32", "48", "-16", "2", "-3", "1"], &[]);
    valid.points = vec![
        rational("0"),
        rational("1"),
        rational("2"),
        bracket("5/2", "3", &["-16", "0", "0", "1"]),
    ];
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q, &valid)?),
        [
            Undefined, Undefined, Undefined, Undefined, Undefined, Undefined, True, False, False
        ]
    );
    // Dropping x = 2 or cbrt(16) must fail completeness.
    assert_eq!(
        run(&q, &witness(&["0", "2", "-3", "1"], &["0", "1", "2"])),
        Err(CertError::CompletenessUnproved)
    );
    let mut missing_two = witness(&["0", "16", "-16", "0", "-1", "1"], &[]);
    missing_two.points = vec![
        rational("0"),
        rational("1"),
        bracket("5/2", "3", &["-16", "0", "0", "1"]),
    ];
    assert_eq!(run(&q, &missing_two), Err(CertError::CompletenessUnproved));
    // Tampering a cell verdict must be rejected by verify.
    let mut cert = proof(q.clone(), valid)?;
    cert.report.cells[6].left = False;
    assert_eq!(
        verify(&q, &cert, Limits::default()),
        Err(CertError::ConclusionMismatch)
    );
    Ok(())
}

#[test]
fn log_polynomial_holes_and_zero_powers_replay_exactly() -> Result {
    // (log_2(x))^2 - 3*log_2(x) + 2 >= 0  <=>  (0, 2] U [4, inf).
    let mut t = vec![x(), n("2"), n("3")];
    let lg = t.len() as u32;
    t.push(apply(Op::Log, &[1, 0]));
    let sq = t.len() as u32;
    t.push(apply(Op::Power, &[lg, 1]));
    let mid = t.len() as u32;
    t.push(apply(Op::Multiply, &[2, lg]));
    let diff = t.len() as u32;
    t.push(apply(Op::Subtract, &[sq, mid]));
    let poly = t.len() as u32;
    t.push(apply(Op::Add, &[diff, 1]));
    let zero = t.len() as u32;
    t.push(n("0"));
    t.push(apply(Op::GreaterEqual, &[poly, zero]));
    let q = query(Goal::Solve, vec![program(t)]);

    // Basis = x(x - 1)(x - 2)(x - 4) = x^4 - 7x^3 + 14x^2 - 8x.
    let valid = witness(&["0", "-8", "14", "-7", "1"], &["0", "1", "2", "4"]);
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q, &valid)?),
        [
            Undefined, Undefined, True, True, True, True, False, True, True
        ]
    );
    assert_eq!(
        run(&q, &witness(&["0", "2", "-3", "1"], &["0", "1", "2"])),
        Err(CertError::CompletenessUnproved)
    );

    // (log_2(x) - 1) / (log_2(x) - 1) vs 1: hole at x = 2.
    let quot = program(vec![
        x(),
        n("2"),
        n("1"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Subtract, &[3, 2]),
        apply(Op::Divide, &[4, 4]),
    ]);
    let w_hole = witness(&["0", "2", "-3", "1"], &["0", "1", "2"]);
    let mut qs = query(Goal::Strict, vec![quot, program(vec![n("1")])]);
    assert_eq!(
        run(&qs, &w_hole)?.decision,
        Decision::Counterexample { cell: 0 }
    );
    qs.goal = Goal::Common;
    assert_eq!(run(&qs, &w_hole)?.decision, Decision::Established);
    let zp = program(vec![
        x(),
        n("2"),
        n("1"),
        n("0"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Subtract, &[4, 2]),
        apply(Op::Power, &[5, 3]),
        apply(Op::Equal, &[6, 2]),
    ]);
    assert_eq!(
        signs(&run(&query(Goal::Solve, vec![zp]), &w_hole)?),
        [Undefined, Undefined, True, True, True, Undefined, True]
    );
    Ok(())
}

#[test]
fn log_sum_retains_individual_argument_domains_before_folding() -> Result {
    // log_2(x) + log_2(x - 2) = 3  =>  x = 4 only (x = -2 is Undefined).
    let p = program(vec![
        x(),
        n("2"),
        n("3"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Subtract, &[0, 1]),
        apply(Op::Log, &[1, 4]),
        apply(Op::Add, &[3, 5]),
        apply(Op::Equal, &[6, 2]),
    ]);
    let q = query(Goal::Solve, vec![p]);
    // P(x) = (x+2)*x*(x-1)*(x-2)*(x-3)*(x-4)*(x^2-2x-1)
    let coeffs = ["0", "-48", "-20", "180", "-131", "-2", "30", "-10", "1"];
    let mut full = witness(&coeffs, &[]);
    let quad = ["-1", "-2", "1"];
    full.points = vec![
        rational("-2"),
        bracket("-1/2", "-1/4", &quad),
        rational("0"),
        rational("1"),
        rational("2"),
        bracket("9/4", "5/2", &quad),
        rational("3"),
        rational("4"),
    ];
    let res = signs(&run(&q, &full)?);
    // x <= 2 => indices 0..=9 are Undefined; x = 4 is index 15 => True.
    assert!(res[..=9].iter().all(|&s| s == State::Undefined));
    assert_eq!(res[15], State::True);
    assert!(res[10..15].iter().all(|&s| s == State::False));
    assert_eq!(res[16], State::False);
    Ok(())
}

#[test]
fn irrational_log_roots_transcendental_holes_and_ln_levels_fail_closed() -> Result {
    let w = witness(&["0", "-1", "1"], &["0", "1"]);
    // (log_2(x))^2 - 2 = 0 (irrational roots +-sqrt(2))
    let p1 = program(vec![
        x(),
        n("2"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Power, &[2, 1]),
        apply(Op::Subtract, &[3, 1]),
        n("0"),
        apply(Op::Equal, &[4, 5]),
    ]);
    assert_eq!(
        run(&query(Goal::Solve, vec![p1]), &w),
        Err(CertError::UnsupportedOperator)
    );
    // ((log_2(x))^2 - 2) / ((log_2(x))^2 - 2) = 1 (transcendental hole)
    let p2 = program(vec![
        x(),
        n("2"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Power, &[2, 1]),
        apply(Op::Subtract, &[3, 1]),
        apply(Op::Divide, &[4, 4]),
        n("1"),
        apply(Op::Equal, &[5, 6]),
    ]);
    assert_eq!(
        run(&query(Goal::Solve, vec![p2]), &w),
        Err(CertError::UnsupportedOperator)
    );
    // ln(log_2(x)) = 1 (nonzero natural log level)
    let w_nest = witness(&["0", "2", "-3", "1"], &["0", "1", "2"]);
    let p3 = program(vec![
        x(),
        n("2"),
        n("1"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Ln, &[3]),
        apply(Op::Equal, &[4, 2]),
    ]);
    assert_eq!(
        run(&query(Goal::Solve, vec![p3]), &w_nest),
        Err(CertError::UnsupportedOperator)
    );
    // Derivative of log_2(x) must stay outside the rational calculus boundary.
    let d_in = program(vec![n("2"), x(), apply(Op::Log, &[0, 1])]);
    assert_eq!(
        run(&query(Goal::Derivative, vec![d_in.clone(), d_in]), &w),
        Err(CertError::UnsupportedOperator)
    );
    Ok(())
}
