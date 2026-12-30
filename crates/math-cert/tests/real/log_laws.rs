//! Fail-closed TCB tests for Stage 14 universal logarithmic laws in `math-cert`:
//! reciprocal base-argument holes, change-of-base base holes, shared-argument
//! non-zero constant refusal, surd-base level sign and monotonicity, and
//! homogeneous degree-2 common-zero detection.
use super::{
    Result, apply, bracket, n, program, query, rational, run, signs, with_levels, witness, x,
};
use math_cert::{CertError, real::*};

#[test]
fn reciprocal_and_change_of_base_preserve_base_holes() -> Result {
    use State::{False, Undefined};
    // 1 / log_{x-1}(x+1) = 0: x = 2 MUST stay Undefined (not True)!
    // Basis (x+1)*x*(x-1)*(x-2) = x^4 - 2x^3 - x^2 + 2x; roots -1, 0, 1, 2.
    let recip_hole = vec![
        x(),
        n("1"),
        n("0"),
        apply(Op::Subtract, &[0, 1]), // 3: x - 1
        apply(Op::Add, &[0, 1]),      // 4: x + 1
        apply(Op::Log, &[3, 4]),      // 5: log_{x-1}(x+1)
        apply(Op::Divide, &[1, 5]),   // 6: 1 / log
        apply(Op::Equal, &[6, 2]),    // 7: = 0
    ];
    let q_rec = query(Goal::Solve, vec![program(recip_hole)]);
    assert_eq!(
        signs(&run(
            &q_rec,
            &witness(&["0", "2", "-1", "-2", "1"], &["-1", "0", "1", "2"])
        )?),
        [
            Undefined, Undefined, Undefined, Undefined, Undefined, Undefined, False, Undefined,
            False
        ]
    );
    // log_{x-5}(x) / log_{x-5}(2) = 2: x = 4 MUST stay Undefined (x - 5 > 0)!
    // Basis x*(x-4)*(x-5)*(x-6) = x^4 - 15x^3 + 74x^2 - 120x; roots 0, 4, 5, 6.
    let cob_hole = vec![
        x(),
        n("5"),
        n("2"),
        apply(Op::Subtract, &[0, 1]), // 3: x - 5
        apply(Op::Log, &[3, 0]),      // 4: log_{x-5}(x)
        apply(Op::Log, &[3, 2]),      // 5: log_{x-5}(2)
        apply(Op::Divide, &[4, 5]),   // 6: quotient
        apply(Op::Equal, &[6, 2]),    // 7: = 2
    ];
    let q_cob = query(Goal::Solve, vec![program(cob_hole)]);
    assert_eq!(
        signs(&run(
            &q_cob,
            &with_levels(
                &["2"],
                &["0", "-120", "74", "-15", "1"],
                &["0", "4", "5", "6"]
            )
        )?),
        [
            Undefined, Undefined, Undefined, Undefined, Undefined, Undefined, False, Undefined,
            False
        ]
    );
    Ok(())
}

#[test]
fn non_pole_reciprocal_sum_fails_closed() -> Result {
    // 1/(1-log_2(x)) + 1/(1-log_3(x)) = 2: x = 1 IS a valid solution (NOT a pole!);
    // must fail closed (TranscendentalSignUnproved), NEVER falsely punch out x = 1!
    // Basis x*(x-1)*(x-2)*(x-3) = x^4 - 6x^3 + 11x^2 - 6x; roots 0, 1, 2, 3.
    let non_pole_recip = vec![
        x(),
        n("1"),
        n("2"),
        n("3"),
        apply(Op::Log, &[2, 0]),      // 4: log_2(x)
        apply(Op::Log, &[3, 0]),      // 5: log_3(x)
        apply(Op::Subtract, &[1, 4]), // 6: 1 - log_2(x)
        apply(Op::Subtract, &[1, 5]), // 7: 1 - log_3(x)
        apply(Op::Divide, &[1, 6]),   // 8: 1 / (1 - log_2(x))
        apply(Op::Divide, &[1, 7]),   // 9: 1 / (1 - log_3(x))
        apply(Op::Add, &[8, 9]),      // 10: sum
        apply(Op::Equal, &[10, 2]),   // 11: = 2
    ];
    assert_eq!(
        run(
            &query(Goal::Solve, vec![program(non_pole_recip)]),
            &with_levels(&["1"], &["0", "-6", "11", "-6", "1"], &["0", "1", "2", "3"])
        ),
        Err(CertError::TranscendentalSignUnproved)
    );
    Ok(())
}

#[test]
fn decreasing_surd_base_needs_the_entire_norm_cut() -> Result {
    use State::{False, True, Undefined};
    // log_{2 - sqrt(3)}(x) >= 1 => (0, 2 - sqrt(3)]; dropping 2 - sqrt(3) fails closed!
    let surd_dec = vec![
        x(),
        n("2"),
        n("3"),
        n("1"),
        apply(Op::Sqrt, &[2]),        // 4: sqrt(3)
        apply(Op::Subtract, &[1, 4]), // 5: 2 - sqrt(3)
        apply(Op::Log, &[5, 0]),      // 6: log_{2-sqrt(3)}(x)
        apply(Op::GreaterEqual, &[6, 3]),
    ];
    let q_surd = query(Goal::Solve, vec![program(surd_dec)]);
    let base = super::quadratics::quadratic("2", "1", 3, Some((-1, 1)));
    // Missing root 2 - sqrt(3) MUST fail closed!
    assert_eq!(
        run(
            &q_surd,
            &Witness {
                quadratics: vec![base.clone()],
                ..with_levels(&["-1"], &["0", "1"], &["0"])
            }
        ),
        Err(CertError::CompletenessUnproved)
    );
    // Exact basis x*(x-2)*(x^2 - 4x + 1) = x^4 - 6x^3 + 9x^2 - 2x: roots 0, 2-sqrt(3), 2, 2+sqrt(3).
    let w_surd = Witness {
        levels: vec!["-1".into()],
        scales: vec![],
        quadratics: vec![base],
        power_relations: vec![],
        power_images: vec![],
        basis: vec!["0".into(), "-2".into(), "9".into(), "-6".into(), "1".into()],
        points: vec![
            rational("0"),
            bracket("1/4", "1/2", &["1", "-4", "1"]),
            rational("2"),
            bracket("7/2", "4", &["1", "-4", "1"]),
        ],
    };
    assert_eq!(
        signs(&run(&q_surd, &w_surd)?),
        [
            Undefined, Undefined, True, True, False, False, False, False, False
        ]
    );
    Ok(())
}

#[test]
fn shared_arguments_do_not_justify_deleting_a_constant() {
    // log_2(x) + log_3(x) = 1 MUST refuse (non-zero constant + exact=false guard)!
    let bad_shared = vec![
        x(),
        n("2"),
        n("3"),
        n("1"),
        apply(Op::Log, &[1, 0]),
        apply(Op::Log, &[2, 0]),
        apply(Op::Add, &[4, 5]),
        apply(Op::Equal, &[6, 3]),
    ];
    let q = query(Goal::Solve, vec![program(bad_shared)]);
    // The narrower partition omits the sign boundary of both logs.
    assert_eq!(
        run(&q, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    // Even with the boundary, positive logarithms and -1 have mixed signs.
    assert_eq!(
        run(&q, &witness(&["0", "-1", "1"], &["0", "1"])),
        Err(CertError::TranscendentalSignUnproved)
    );
}

#[test]
fn homog_quad_definite_detects_common_zero_and_rejects_missing_cut() -> Result {
    use State::{False, True, Undefined};
    // log_2(x)^2 + log_2(x)*log_3(x) + log_3(x)^2 > 0: x = 1 is 0 (False!), missing x = 1 fails!
    let def_quad = vec![
        x(),
        n("2"),
        n("3"),
        n("0"),
        apply(Op::Log, &[1, 0]),      // 4: log_2(x)
        apply(Op::Log, &[2, 0]),      // 5: log_3(x)
        apply(Op::Power, &[4, 1]),    // 6: log_2(x)^2
        apply(Op::Multiply, &[4, 5]), // 7: log_2(x)*log_3(x)
        apply(Op::Power, &[5, 1]),    // 8: log_3(x)^2
        apply(Op::Add, &[6, 7]),      // 9
        apply(Op::Add, &[9, 8]),      // 10
        apply(Op::Greater, &[10, 3]), // 11: > 0
    ];
    let q_def = query(Goal::Solve, vec![program(def_quad)]);
    assert_eq!(
        signs(&run(&q_def, &witness(&["0", "-1", "1"], &["0", "1"]))?),
        [Undefined, Undefined, True, False, True]
    );
    assert_eq!(
        run(&q_def, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}
