//! Direct independent replay and adversarial tampering tests for `LogRat`
//! and `Factored(Log)` in `math-cert`.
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
    let valid = witness(&["0", "-2", "1"], &["0", "2"]);
    use State::{True, Undefined};
    assert_eq!(
        signs(&run(&q, &valid)?),
        [Undefined, Undefined, True, Undefined, True]
    );
    // Dropping the cancelled pole x = 2 must be rejected.
    assert_eq!(
        run(&q, &witness(&["0", "1"], &["0"])),
        Err(CertError::CompletenessUnproved)
    );
    // Dropping the domain boundary x = 0 must be rejected.
    assert_eq!(
        run(&q, &witness(&["-2", "1"], &["2"])),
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
        Err(CertError::UnsupportedOperator)
    );

    // log_2(x) = 10000 -> exceeds MAX_LOG_ROOT_NUM, must reject cleanly without panic.
    let mut t2 = vec![x(), n("2"), n("10000")];
    let lx2 = log_base(1, 0, &mut t2);
    t2.push(apply(Op::Equal, &[lx2, 2]));
    let q2 = query(Goal::Solve, vec![program(t2)]);
    assert_eq!(
        run(&q2, &witness(&["0", "1"], &["0"])),
        Err(CertError::UnsupportedOperator)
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
