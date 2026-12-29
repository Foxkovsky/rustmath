//! Direct independent replay and adversarial tampering tests for `LogRat`
//! and `Factored(Log)` in `math-cert`.
use super::same_base::with_image;
use super::*;

fn log_base(base: u32, arg: u32, t: &mut Vec<Term>) -> u32 {
    let out = t.len() as u32;
    t.push(apply(Op::Log, &[base, arg]));
    out
}

#[test]
fn log_rat_preserves_cancelled_poles_and_rejects_missing_cuts() -> Result {
    // (log_2(x) - 1) / (log_2(x) - 1) = 1 => domain (0, 2) U (2, inf), True on domain.
    let mut t = vec![x(), n("2"), n("1")];
    let lx = log_base(1, 0, &mut t);
    let diff = t.len() as u32;
    t.push(apply(Op::Subtract, &[lx, 2]));
    let quot = t.len() as u32;
    t.push(apply(Op::Divide, &[diff, diff]));
    t.push(apply(Op::Equal, &[quot, 2]));
    let q = query(Goal::Solve, vec![program(t)]);

    // Valid basis x(x - 2) = x^2 - 2x with points 0, 2.
    let valid = with_levels(&["1"], &["0", "-2", "1"], &["0", "2"]);
    use State::{True, Undefined};
    assert_eq!(
        signs(&run(&q, &valid)?),
        [Undefined, Undefined, True, Undefined, True]
    );
    // Dropping the cancelled pole x = 2 must be rejected.
    assert_eq!(
        run(&q, &with_levels(&["1"], &["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    // Dropping the domain boundary x = 0 must be rejected.
    assert_eq!(
        run(&q, &with_levels(&["1"], &["-2", "1"], &["2"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn reciprocal_log_cancellation_keeps_base_neq_one_hole() -> Result {
    // log_x(2) * log_2(x) = 1 => domain (0, 1) U (1, inf), True on domain.
    let mut t = vec![x(), n("2"), n("1")];
    let a = log_base(0, 1, &mut t);
    let b = log_base(1, 0, &mut t);
    let prod = t.len() as u32;
    t.push(apply(Op::Multiply, &[a, b]));
    t.push(apply(Op::Equal, &[prod, 2]));
    let q = query(Goal::Solve, vec![program(t)]);

    let valid = witness(&["0", "-1", "1"], &["0", "1"]);
    use State::{True, Undefined};
    assert_eq!(
        signs(&run(&q, &valid)?),
        [Undefined, Undefined, True, Undefined, True]
    );
    // Omitting x = 1 from basis must fail.
    assert_eq!(
        run(&q, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn log_rat_rejects_multiple_irrational_roots_and_large_levels_fail_closed() {
    // ((log_2(x))^2 - 2)^2 > 0 has irrational double roots 2^{+-sqrt(2)} -> must reject.
    let mut t = vec![x(), n("2"), n("0")];
    let lx = log_base(1, 0, &mut t);
    let sq = t.len() as u32;
    t.push(apply(Op::Power, &[lx, 1]));
    let sub = t.len() as u32;
    t.push(apply(Op::Subtract, &[sq, 1]));
    let sq2 = t.len() as u32;
    t.push(apply(Op::Power, &[sub, 1]));
    t.push(apply(Op::Greater, &[sq2, 2]));
    let q = query(Goal::Solve, vec![program(t)]);
    assert_eq!(
        run(&q, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );

    // log_2(x) = 10000 -> has no level evidence within the accepted bounds, must reject cleanly without panic.
    let mut t2 = vec![x(), n("2"), n("10000")];
    let lx2 = log_base(1, 0, &mut t2);
    t2.push(apply(Op::Equal, &[lx2, 2]));
    let q2 = query(Goal::Solve, vec![program(t2)]);
    assert_eq!(
        run(&q2, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );

    // (-sqrt(2))^{log_2(x)} = 1 -> negative constant radical base must reject cleanly.
    let mut t3 = vec![x(), n("2"), n("1")];
    let s2 = t3.len() as u32;
    t3.push(apply(Op::Sqrt, &[1]));
    let ns2 = t3.len() as u32;
    t3.push(apply(Op::Negate, &[s2]));
    let lx3 = log_base(1, 0, &mut t3);
    let pw = t3.len() as u32;
    t3.push(apply(Op::Power, &[ns2, lx3]));
    t3.push(apply(Op::Equal, &[pw, 2]));
    let q3 = query(Goal::Solve, vec![program(t3)]);
    assert_eq!(
        run(&q3, &witness(&["0", "1"], &["0"])),
        Err(CertError::UnsupportedOperator)
    );
}

#[test]
fn exp_of_log_and_log_of_exp_reject_missing_domain_and_base_cuts() -> Result {
    let mut t = vec![x(), n("1"), n("2"), n("3"), n("5")];
    let neg5 = t.len() as u32;
    t.push(apply(Op::Negate, &[4]));
    let half = t.len() as u32;
    t.push(apply(Op::Divide, &[1, 2]));
    let xm1 = t.len() as u32;
    t.push(apply(Op::Subtract, &[0, 1]));
    let lg = log_base(3, xm1, &mut t);
    let pw = t.len() as u32;
    t.push(apply(Op::Power, &[half, lg]));
    t.push(apply(Op::Greater, &[pw, neg5]));
    let q = query(Goal::Solve, vec![program(t)]);

    use State::{True, Undefined};
    assert_eq!(
        signs(&run(&q, &witness(&["-1", "1"], &["1"]))?),
        [Undefined, Undefined, True]
    );
    assert_eq!(
        run(&q, &witness(&["1"], &[])),
        Err(CertError::CompletenessUnproved)
    );

    let mut t3 = vec![x(), n("2"), n("0")];
    let l1 = log_base(1, 0, &mut t3);
    let l2 = log_base(1, l1, &mut t3);
    let l3 = log_base(1, l2, &mut t3);
    let l4 = log_base(1, l3, &mut t3);
    t3.push(apply(Op::Greater, &[l4, 2]));
    let q3 = query(Goal::Solve, vec![program(t3)]);
    assert_eq!(
        run(
            &q3,
            &with_levels(
                &["1", "2", "4"],
                &["0", "-8", "14", "-7", "1"],
                &["0", "1", "2", "4"]
            )
        ),
        Err(CertError::UnsupportedOperator)
    );
    Ok(())
}

#[test]
fn scale_diff_exp_alignment_replays_and_rejects_dropped_root() -> Result {
    let mut t = vec![x(), n("4"), n("3"), n("2"), n("1")];
    let sx = t.len() as u32;
    t.push(apply(Op::Sqrt, &[0]));
    let lhs = t.len() as u32;
    t.push(apply(Op::Power, &[1, 0]));
    let sxx = t.len() as u32;
    t.push(apply(Op::Add, &[sx, 0]));
    let p2 = t.len() as u32;
    t.push(apply(Op::Power, &[3, sxx]));
    let m2 = t.len() as u32;
    t.push(apply(Op::Multiply, &[2, p2]));
    let op_sx = t.len() as u32;
    t.push(apply(Op::Add, &[4, sx]));
    let p4 = t.len() as u32;
    t.push(apply(Op::Power, &[1, op_sx]));
    let rhs = t.len() as u32;
    t.push(apply(Op::Add, &[m2, p4]));
    t.push(apply(Op::LessEqual, &[lhs, rhs]));
    let q = query(Goal::Solve, vec![program(t)]);

    use State::{False, True, Undefined};
    // With t=sqrt(x), t^2-t-2=(t-2)(t+1) projects to 1 and 4.
    let projected = |p: &[&str], roots: &[&str]| {
        with_image(
            with_scales(&["-2"], with_levels(&["2"], p, roots)),
            2,
            &["-2", "-1", "1"],
            &["4", "-5", "1"],
            &["3/2"],
        )
    };
    // Basis x(x - 1)(x - 2)(x - 4) = x^4 - 7x^3 + 14x^2 - 8x with points 0, 1, 2, 4.
    assert_eq!(
        signs(&run(
            &q,
            &projected(&["0", "-8", "14", "-7", "1"], &["0", "1", "2", "4"])
        )?),
        [Undefined, True, True, True, True, True, True, True, False]
    );
    // Dropping root x = 4 must fail closed.
    assert_eq!(
        run(&q, &projected(&["0", "2", "-3", "1"], &["0", "1", "2"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn varexp_replays_tangent_unit_and_rejects_missing_cuts() -> Result {
    // (x^2 - 2x + 2)^{x - 5} >= 1 => domain R, True on {1} U [5, inf).
    let mut t = vec![x(), n("2"), n("5"), n("1")];
    let x2 = t.len() as u32;
    t.push(apply(Op::Power, &[0, 1]));
    let two_x = t.len() as u32;
    t.push(apply(Op::Multiply, &[1, 0]));
    let sub = t.len() as u32;
    t.push(apply(Op::Subtract, &[x2, two_x]));
    let base = t.len() as u32;
    t.push(apply(Op::Add, &[sub, 1]));
    let exp = t.len() as u32;
    t.push(apply(Op::Subtract, &[0, 2]));
    let pw = t.len() as u32;
    t.push(apply(Op::Power, &[base, exp]));
    t.push(apply(Op::GreaterEqual, &[pw, 3]));
    let q = query(Goal::Solve, vec![program(t)]);

    use State::{False, True};
    // Basis (x^2 - 2x + 2)(x - 1)(x - 5) = x^4 - 8x^3 + 19x^2 - 22x + 10; roots 1, 5.
    assert_eq!(
        signs(&run(
            &q,
            &witness(&["10", "-22", "19", "-8", "1"], &["1", "5"])
        )?),
        [False, True, False, True, True]
    );
    // Dropping tangent point x = 1 or irreducible base factor must fail closed.
    assert_eq!(
        run(&q, &witness(&["-10", "12", "-7", "1"], &["5"])),
        Err(CertError::CompletenessUnproved)
    );
    assert_eq!(
        run(&q, &witness(&["5", "-6", "1"], &["1", "5"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}
#[test]
fn log_base_align_fails_closed_on_missing_hole() -> Result {
    // log_{x^2}(4) + log_x(4) = 3 => 3 log_x(2) = 3 => x = 2 on (0,1) U (1,inf).
    let t = vec![
        x(),
        n("2"),
        n("4"),
        n("3"),
        apply(Op::Power, &[0, 1]), // 4: x^2
        apply(Op::Log, &[4, 2]),   // 5: log_{x^2}(4)
        apply(Op::Log, &[0, 2]),   // 6: log_x(4)
        apply(Op::Add, &[5, 6]),   // 7: sum
        apply(Op::Equal, &[7, 3]), // 8: sum = 3
    ];
    let q = query(Goal::Solve, vec![program(t)]);
    use State::{False, True, Undefined};
    // Basis x(x + 1)(x - 1)(x - 2) = x^4 - 2x^3 - x^2 + 2x; roots -1, 0, 1, 2.
    assert_eq!(
        signs(&run(
            &q,
            &with_levels(&["1"], &["0", "2", "-1", "-2", "1"], &["-1", "0", "1", "2"])
        )?),
        [
            Undefined, Undefined, Undefined, Undefined, False, Undefined, False, True, False
        ]
    );
    // Dropping x = 1 hole must fail closed.
    assert_eq!(
        run(
            &q,
            &with_levels(&["1"], &["0", "-2", "-1", "1"], &["-1", "0", "2"])
        ),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn varexp_power_log_collapse_fails_closed_on_missing_base_cut() -> Result {
    // (x - 2)^{2 log_{(x-2)^2}(x + 1)} = 5 => x = 4 on (2,3) U (3,inf).
    let t = vec![
        x(),
        n("2"),
        n("1"),
        n("5"),
        apply(Op::Subtract, &[0, 1]), // 4: x - 2
        apply(Op::Power, &[4, 1]),    // 5: (x - 2)^2
        apply(Op::Add, &[0, 2]),      // 6: x + 1
        apply(Op::Log, &[5, 6]),      // 7: log_{(x-2)^2}(x + 1)
        apply(Op::Multiply, &[1, 7]), // 8: 2 * log_{(x-2)^2}(x + 1)
        apply(Op::Power, &[4, 8]),    // 9: (x - 2)^{...}
        apply(Op::Equal, &[9, 3]),    // 10: ... = 5
    ];
    let q = query(Goal::Solve, vec![program(t)]);
    use State::{False, True, Undefined};
    // Full basis (x+1)(x-1)(x-2)(x-3)(x-4) = x^5 - 9x^4 + 25x^3 - 15x^2 - 26x + 24.
    assert_eq!(
        signs(&run(
            &q,
            &witness(
                &["24", "-26", "-15", "25", "-9", "1"],
                &["-1", "1", "2", "3", "4"],
            )
        )?),
        [
            Undefined, Undefined, Undefined, Undefined, Undefined, Undefined, False, Undefined,
            False, True, False,
        ]
    );
    // Dropping x = 2 or x = 3 must fail closed.
    assert_eq!(
        run(
            &q,
            &witness(&["-12", "7", "11", "-7", "1"], &["-1", "1", "3", "4"])
        ),
        Err(CertError::CompletenessUnproved)
    );
    assert_eq!(
        run(
            &q,
            &witness(&["-8", "6", "7", "-6", "1"], &["-1", "1", "2", "4"])
        ),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn trans_rad_rejects_missing_domain_cut_and_zero_times_undefined() -> Result {
    // sqrt(log_2 x - 1) = 1 => domain [2, inf), solution {4}.
    let t = vec![
        x(),
        n("2"),
        n("1"),
        apply(Op::Log, &[1, 0]),      // 3: log_2 x
        apply(Op::Subtract, &[3, 2]), // 4: log_2 x - 1
        apply(Op::Sqrt, &[4]),        // 5: sqrt(log_2 x - 1)
        apply(Op::Equal, &[5, 2]),    // 6: ... = 1
    ];
    let q = query(Goal::Solve, vec![program(t)]);
    use State::{False, True, Undefined};
    // Basis x(x - 2)(x - 4) = x^3 - 6x^2 + 8x; roots 0, 2, 4.
    assert_eq!(
        signs(&run(
            &q,
            &with_levels(&["1", "2"], &["0", "8", "-6", "1"], &["0", "2", "4"])
        )?),
        [Undefined, Undefined, Undefined, False, False, True, False]
    );
    // Dropping x = 2 domain cut must fail closed.
    assert_eq!(
        run(
            &q,
            &with_levels(&["1", "2"], &["0", "-4", "1"], &["0", "4"])
        ),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
}

#[test]
fn trans_rad_factored_trap_and_abs_zero_possible_fail_closed() -> Result {
    use State::{False, True, Undefined};
    // Factored 0 * undefined trap: sqrt(2^{x^2 - 4} - 1) * (x - 1) <= 0 => x = 1 MUST be Undefined!
    let f = vec![
        x(),
        n("2"),
        n("4"),
        n("1"),
        n("0"),
        apply(Op::Power, &[0, 1]),     // 5: x^2
        apply(Op::Subtract, &[5, 2]),  // 6: x^2 - 4
        apply(Op::Power, &[1, 6]),     // 7: 2^{x^2 - 4}
        apply(Op::Subtract, &[7, 3]),  // 8: 2^{x^2 - 4} - 1
        apply(Op::Sqrt, &[8]),         // 9: sqrt(...)
        apply(Op::Subtract, &[0, 3]),  // 10: x - 1
        apply(Op::Multiply, &[9, 10]), // 11: prod
        apply(Op::LessEqual, &[11, 4]),
    ];
    let qf = query(Goal::Solve, vec![program(f)]);
    // Basis (x + 2)(x - 1)(x - 2) = x^3 - x^2 - 4x + 4; roots -2, 1, 2.
    assert_eq!(
        signs(&run(
            &qf,
            &with_levels(&["4"], &["4", "-4", "-1", "1"], &["-2", "1", "2"])
        )?),
        [True, True, Undefined, Undefined, Undefined, True, False]
    );
    // |2^x - 3| > 0 must fail closed (cannot omit x = log_2 3 when U == 0).
    let g = vec![
        x(),
        n("2"),
        n("3"),
        n("0"),
        apply(Op::Power, &[1, 0]),
        apply(Op::Subtract, &[4, 2]),
        apply(Op::Abs, &[5]),
        apply(Op::Greater, &[6, 3]),
    ];
    let qg = query(Goal::Solve, vec![program(g)]);
    assert_eq!(
        run(&qg, &witness(&["2", "-3", "1"], &["1", "2"])),
        Err(CertError::CompletenessUnproved)
    );
    Ok(())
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
    assert_eq!(
        signs(&run(
            &q,
            &with_scales(&["-1", "1"], witness(&["0", "1"], &["0"]))
        )?),
        [True, False, False]
    );
    assert!(
        run(
            &q,
            &with_scales(&["-1", "1"], witness(&["-1", "1"], &["1"]))
        )
        .is_err()
    );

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
    assert_eq!(
        signs(&run(&q_neg, &witness(&["0", "1"], &["0"]))?),
        [Undefined, Undefined, Undefined]
    );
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
    assert_eq!(
        signs(&run(&q, &with_levels(&["-2", "2"], &["-2", "1"], &["2"]))?),
        [False, True, True]
    );
    assert!(run(&q, &with_levels(&["-2", "2"], &["-1", "1"], &["1"])).is_err());
    Ok(())
}
