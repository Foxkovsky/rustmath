//! Fail-closed TCB tests for `LinCombo` domain-hole preservation, missing-cut
//! rejection, and unfactorable linear-sum refusal in `math-cert`.
use super::{
    Result, apply, n, program, query, run, signs, with_levels, with_relation, with_scales, witness,
    x,
};
use math_cert::{CertError, real::*};

#[test]
fn lin_combo_preserves_cancelled_hole_and_rejects_missing_cut() -> Result {
    use State::{False, True, Undefined};
    // (x/x)*2^x - 2^x + 3^x = 1 => hole at x = 0 MUST stay Undefined!
    let hole = vec![
        x(),
        n("2"),
        n("3"),
        n("1"),
        apply(Op::Divide, &[0, 0]),   // 4: x/x
        apply(Op::Power, &[1, 0]),    // 5: 2^x
        apply(Op::Multiply, &[4, 5]), // 6: (x/x)*2^x
        apply(Op::Subtract, &[6, 5]), // 7: (x/x)*2^x - 2^x
        apply(Op::Power, &[2, 0]),    // 8: 3^x
        apply(Op::Add, &[7, 8]),      // 9: ... + 3^x
        apply(Op::Equal, &[9, 3]),    // 10: ... = 1
    ];
    let q_hole = query(Goal::Solve, vec![program(hole)]);
    assert_eq!(
        signs(&run(&q_hole, &witness(&["0", "1"], &["0"]))?),
        [False, Undefined, False]
    );
    // 25*2^x - 10^x + 5^x > 25 => (0, 2); dropping x = 2 must fail closed.
    let four = vec![
        x(),
        n("25"),
        n("2"),
        n("10"),
        n("5"),
        apply(Op::Power, &[2, 0]),    // 5: 2^x
        apply(Op::Multiply, &[1, 5]), // 6: 25*2^x
        apply(Op::Power, &[3, 0]),    // 7: 10^x
        apply(Op::Subtract, &[6, 7]), // 8: 25*2^x - 10^x
        apply(Op::Power, &[4, 0]),    // 9: 5^x
        apply(Op::Add, &[8, 9]),      // 10: ... + 5^x
        apply(Op::Greater, &[10, 1]), // 11: ... > 25
    ];
    let q_four = query(Goal::Solve, vec![program(four)]);
    assert_eq!(
        signs(&run(
            &q_four,
            &with_scales(&["1"], with_levels(&["2"], &["0", "-2", "1"], &["0", "2"]))
        )?),
        [False, False, True, False, False]
    );
    assert_eq!(
        run(
            &q_four,
            &with_scales(&["1"], with_levels(&["2"], &["0", "1"], &["0"]))
        ),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn lin_combo_rejects_unfactorable_four_term_sum() -> Result {
    // 10^x + 5^x + 2^x = 4 cannot be factored; must fail closed.
    let unfac = vec![
        x(),
        n("10"),
        n("5"),
        n("2"),
        n("4"),
        apply(Op::Power, &[1, 0]),
        apply(Op::Power, &[2, 0]),
        apply(Op::Power, &[3, 0]),
        apply(Op::Add, &[5, 6]),
        apply(Op::Add, &[8, 7]),
        apply(Op::Equal, &[9, 4]),
    ];
    let q = query(Goal::Solve, vec![program(unfac)]);
    assert_eq!(
        run(&q, &witness(&["0", "1"], &["0"])),
        Err(CertError::TranscendentalSignUnproved)
    );
    Ok(())
}

#[test]
fn lin_combo_div_missing_cut_and_log_merge_basis_fail_closed() -> Result {
    use State::{False, True, Undefined};
    // ((x - 1)*2^x + (x - 1)*3^x) / (x - 1) = 2^x + 3^x; missing cut x = 1 MUST fail closed!
    let div_hole = vec![
        x(),
        n("1"),
        n("2"),
        n("3"),
        apply(Op::Subtract, &[0, 1]), // 4: x - 1
        apply(Op::Power, &[2, 0]),    // 5: 2^x
        apply(Op::Power, &[3, 0]),    // 6: 3^x
        apply(Op::Multiply, &[4, 5]), // 7: (x-1)*2^x
        apply(Op::Multiply, &[4, 6]), // 8: (x-1)*3^x
        apply(Op::Add, &[7, 8]),      // 9: sum
        apply(Op::Divide, &[9, 4]),   // 10: / (x-1)
        apply(Op::Add, &[5, 6]),      // 11: 2^x + 3^x
        apply(Op::Equal, &[10, 11]),  // 12: eq
    ];
    let q_div = query(Goal::Solve, vec![program(div_hole)]);
    let div_res = run(&q_div, &witness(&["-1", "1"], &["1"]));
    assert!(div_res.is_ok(), "q_div failed: {div_res:?}");
    assert_eq!(signs(&div_res?), [True, Undefined, True]);
    assert_eq!(
        run(&q_div, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    // x * log_2(x^2) + 1 = 2x + 2 * log_4(x): roots {1/2, 2} on (0, inf).
    let lg = vec![
        x(),
        n("2"),
        n("1"),
        n("4"),
        apply(Op::Power, &[0, 1]),    // 4: x^2
        apply(Op::Log, &[1, 4]),      // 5: log_2(x^2)
        apply(Op::Multiply, &[0, 5]), // 6: x*log_2(x^2)
        apply(Op::Add, &[6, 2]),      // 7: lhs
        apply(Op::Multiply, &[1, 0]), // 8: 2x
        apply(Op::Log, &[3, 0]),      // 9: log_4(x)
        apply(Op::Multiply, &[1, 9]), // 10: 2*log_4(x)
        apply(Op::Add, &[8, 10]),     // 11: rhs
        apply(Op::Equal, &[7, 11]),   // 12: eq
    ];
    let q_lg = query(Goal::Solve, vec![program(lg)]);
    // Monic basis (x+2)*x*(x-1/2)*(x-2) = x^4 - 0.5x^3 - 4x^2 + 2x; roots -2, 0, 1/2, 2.
    let lg_res = run(
        &q_lg,
        &with_relation(
            with_levels(
                &["2"],
                &["0", "2", "-4", "-1/2", "1"],
                &["-2", "0", "1/2", "2"],
            ),
            (1, 0, 2),
        ),
    );
    assert!(lg_res.is_ok(), "q_lg failed: {lg_res:?}");
    assert_eq!(
        signs(&lg_res?),
        [
            Undefined, Undefined, Undefined, Undefined, False, True, False, True, False
        ]
    );
    Ok(())
}

#[test]
fn lin_combo_even_multiplicity_cancelled_hole_fails_closed() -> Result {
    use State::{True, Undefined};
    // ((x-1)^2*2^x + (x-1)^2*3^x)/(x-1)^2 = 2^x + 3^x: missing cut x = 1 MUST fail closed!
    let even_hole = vec![
        x(),
        n("1"),
        n("2"),
        n("3"),
        apply(Op::Subtract, &[0, 1]), // 4: x - 1
        apply(Op::Power, &[4, 2]),    // 5: (x - 1)^2
        apply(Op::Power, &[2, 0]),    // 6: 2^x
        apply(Op::Power, &[3, 0]),    // 7: 3^x
        apply(Op::Multiply, &[5, 6]), // 8: (x-1)^2 * 2^x
        apply(Op::Multiply, &[5, 7]), // 9: (x-1)^2 * 3^x
        apply(Op::Add, &[8, 9]),      // 10: sum
        apply(Op::Divide, &[10, 5]),  // 11: / (x-1)^2
        apply(Op::Add, &[6, 7]),      // 12: 2^x + 3^x
        apply(Op::Equal, &[11, 12]),  // 13: eq
    ];
    let q_even = query(Goal::Solve, vec![program(even_hole)]);
    assert_eq!(
        signs(&run(&q_even, &witness(&["-1", "1"], &["1"]))?),
        [True, Undefined, True]
    );
    assert_eq!(
        run(&q_even, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn translation_rejects_one_sided_dominance() -> Result {
    let claim = |a: &str, b: &str| {
        let terms = vec![
            x(),
            n("2"),
            n("3"),
            n("5"),
            n(a),
            n("10"),
            n(b),
            n("0"),
            apply(Op::Power, &[1, 0]),
            apply(Op::Power, &[2, 0]),
            apply(Op::Power, &[3, 0]),
            apply(Op::Multiply, &[4, 8]),
            apply(Op::Multiply, &[5, 9]),
            apply(Op::Multiply, &[6, 10]),
            apply(Op::Subtract, &[11, 12]),
            apply(Op::Add, &[14, 13]),
            apply(Op::Equal, &[15, 7]),
        ];
        query(Goal::Solve, vec![program(terms)])
    };
    let w = with_scales(&["1"], with_levels(&["1"], &["0", "-1", "1"], &["0", "1"]));
    assert_eq!(signs(&run(&claim("15", "6"), &w)?), [State::False; 5]);
    // At 1, (30,-30,5) has nonnegative prefixes but the sum is
    // negative at 2. (2,-30,30) passes in reverse but fails at 0.
    for q in [claim("15", "1"), claim("1", "6")] {
        assert_eq!(run(&q, &w), Err(CertError::TranscendentalSignUnproved));
    }
    Ok(())
}
