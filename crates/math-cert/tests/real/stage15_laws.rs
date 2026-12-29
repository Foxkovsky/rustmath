//! Stage 15 independent TCB replay & adversarial soundness tests:
//! Law A1 (`VarExp` in `LinCombo` with cell-by-cell sign dispatch),
//! Law A2 (base-swap `a^{log_c b} = b^{log_c a}`),
//! Law B (algebraic-denominator `Factored` lifting in `LinCombo`),
//! Law C (homogeneous degree-2 logarithmic quotients).
use super::{Result, apply, n, program, query, run, signs, with_levels, witness, x};
use math_cert::{CertError, real::*};

#[test]
fn varexp_lin_combo_preserves_zero_of_coeff_and_rejects_missing_cut() -> Result {
    use State::{False, True, Undefined};
    // (x - 3) * x^{log_2(x)} - (x - 3) * 2 = 0 on x > 0 => roots {1/2, 2, 3}.
    // Basis x*(2x-1)*(x-2)*(x-3) = 2x^4 - 11x^3 + 17x^2 - 6x.
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("3"),
            apply(Op::Subtract, &[0, 1]),
            n("2"),
            apply(Op::Log, &[3, 0]),
            apply(Op::Power, &[0, 4]),
            apply(Op::Multiply, &[2, 5]),
            apply(Op::Multiply, &[2, 3]),
            apply(Op::Subtract, &[6, 7]),
            n("0"),
            apply(Op::Equal, &[8, 9]),
        ])],
    );
    let w = with_levels(
        &["-1", "1"],
        &["0", "-3", "17/2", "-11/2", "1"],
        &["0", "1/2", "2", "3"],
    );
    assert_eq!(
        signs(&run(&q, &w)?),
        [
            Undefined, Undefined, False, True, False, True, False, True, False
        ]
    );
    // Forgery: dropping x = 3 (zero of alg_1) MUST fail closed.
    let bad_missing_3 = with_levels(&["-1", "1"], &["0", "1", "-5/2", "1"], &["0", "1/2", "2"]);
    assert!(matches!(
        run(&q, &bad_missing_3),
        Err(CertError::CompletenessUnproved)
    ));
    // Forgery: dropping x = 0 (domain boundary of VarExp) MUST fail closed.
    let bad_missing_0 = with_levels(
        &["-1", "1"],
        &["-3", "17/2", "-11/2", "1"],
        &["1/2", "2", "3"],
    );
    assert!(matches!(
        run(&q, &bad_missing_0),
        Err(CertError::CompletenessUnproved)
    ));
    // Priority of valid over s1 == 0: (x - 1) * (x - 1)^x + 1 = 0 must be Undefined on (-inf, 1].
    let q_dom = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("1"),
            apply(Op::Subtract, &[0, 1]),
            apply(Op::Power, &[2, 0]),
            apply(Op::Multiply, &[2, 3]),
            apply(Op::Add, &[4, 1]),
            n("0"),
            apply(Op::Equal, &[5, 6]),
        ])],
    );
    assert_eq!(
        signs(&run(&q_dom, &witness(&["-1", "1"], &["1"]))?),
        [Undefined, Undefined, False]
    );
    Ok(())
}

#[test]
fn varexp_base_swap_preserves_positive_domain_and_rejects_nonpositive() -> Result {
    use State::{True, Undefined};
    // x^{log_2(5)} - 5^{log_2(x)} = 0 is identically True on (0, inf) and Undefined on (-inf, 0].
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("2"),
            n("5"),
            apply(Op::Log, &[1, 2]),
            apply(Op::Power, &[0, 3]),
            apply(Op::Log, &[1, 0]),
            apply(Op::Power, &[2, 5]),
            apply(Op::Subtract, &[4, 6]),
            n("0"),
            apply(Op::Equal, &[7, 8]),
        ])],
    );
    assert_eq!(
        signs(&run(&q, &witness(&["0", "1"], &["0"]))?),
        [Undefined, Undefined, True]
    );
    assert!(matches!(
        run(&q, &witness(&["1"], &[])),
        Err(CertError::CompletenessUnproved)
    ));
    Ok(())
}

#[test]
fn factored_plain_den_zero_numerator_still_excludes_pole() -> Result {
    use State::{False, True, Undefined};
    // (0 * 2^x) / (x - 2) + 2^x = 2 => x = 1, strictly Undefined at x = 2.
    // Basis (x-1)*(x-2) = x^2 - 3x + 2.
    let q = query(
        Goal::Solve,
        vec![program(vec![
            n("0"),
            n("2"),
            x(),
            apply(Op::Power, &[1, 2]),
            apply(Op::Multiply, &[0, 3]),
            apply(Op::Subtract, &[2, 1]),
            apply(Op::Divide, &[4, 5]),
            apply(Op::Add, &[6, 3]),
            apply(Op::Equal, &[7, 1]),
        ])],
    );
    assert_eq!(
        signs(&run(
            &q,
            &with_levels(&["1"], &["2", "-3", "1"], &["1", "2"])
        )?),
        [False, True, False, Undefined, False]
    );
    assert!(matches!(
        run(&q, &with_levels(&["1"], &["-1", "1"], &["1"])),
        Err(CertError::CompletenessUnproved)
    ));
    Ok(())
}

#[test]
fn homog_log_quotient_keeps_pole_when_numerator_cancels() -> Result {
    use State::{True, Undefined};
    // log_2(x+1)/log_2(x) - log_2(x+1)/log_2(x) = 0 must stay Undefined at x = 1 and x <= 0.
    // Basis (x+1)*x*(x-1) = x^3 - x.
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("1"),
            apply(Op::Add, &[0, 1]),
            n("2"),
            apply(Op::Log, &[3, 2]),
            apply(Op::Log, &[3, 0]),
            apply(Op::Divide, &[4, 5]),
            apply(Op::Subtract, &[6, 6]),
            n("0"),
            apply(Op::Equal, &[7, 8]),
        ])],
    );
    assert_eq!(
        signs(&run(
            &q,
            &witness(&["0", "-1", "0", "1"], &["-1", "0", "1"])
        )?),
        [
            Undefined, Undefined, Undefined, Undefined, True, Undefined, True
        ]
    );
    assert!(matches!(
        run(&q, &witness(&["0", "1", "1"], &["-1", "0"])),
        Err(CertError::CompletenessUnproved)
    ));
    Ok(())
}

#[test]
fn log_of_same_base_power_preserves_domain_and_parity() -> Result {
    use State::{False, True, Undefined};
    // 2 * x^{10/3} constructs Value::SameBase; log_2(2*x^{10/3}) = 1 + (5/3)*log_2(x^2)
    // equals 13/3 at x = -2 and x = 2 (minimal basis x*(x^2 - 4) = x^3 - 4x).
    let q_even = query(
        Goal::Solve,
        vec![program(vec![
            n("2"),
            x(),
            n("10"),
            n("3"),
            apply(Op::Divide, &[2, 3]),
            apply(Op::Power, &[1, 4]),
            apply(Op::Multiply, &[0, 5]),
            apply(Op::Log, &[0, 6]),
            n("13"),
            apply(Op::Divide, &[8, 3]),
            apply(Op::Equal, &[7, 9]),
        ])],
    );
    assert_eq!(
        signs(&run(
            &q_even,
            &with_levels(&["2"], &["0", "-4", "0", "1"], &["-2", "0", "2"])
        )?),
        [False, True, False, Undefined, False, True, False]
    );
    // Forgery: dropping negative root x = -2 MUST fail closed.
    assert!(matches!(
        run(
            &q_even,
            &with_levels(&["2"], &["0", "-2", "1"], &["0", "2"])
        ),
        Err(CertError::CompletenessUnproved)
    ));
    // Odd numerator: 2 * x^{5/3} is SameBase with neg = -2*u^5; log_2(2*x^{5/3}) = 8/3 => x = 2.
    let q_odd = query(
        Goal::Solve,
        vec![program(vec![
            n("2"),
            x(),
            n("5"),
            n("3"),
            apply(Op::Divide, &[2, 3]),
            apply(Op::Power, &[1, 4]),
            apply(Op::Multiply, &[0, 5]),
            apply(Op::Log, &[0, 6]),
            n("8"),
            apply(Op::Divide, &[8, 3]),
            apply(Op::Equal, &[7, 9]),
        ])],
    );
    assert_eq!(
        signs(&run(
            &q_odd,
            &with_levels(&["1"], &["0", "-2", "1"], &["0", "2"])
        )?),
        [Undefined, Undefined, False, True, False]
    );
    Ok(())
}
