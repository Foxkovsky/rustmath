//! Handwritten evidence over x. No elimination code participates in replay.
use super::{
    CertError, Certificate, Limits, Op, Result, apply, branch, n, program, proof, replay, section,
    var, witness, x,
};
use section::Block;

fn pencil() -> Certificate {
    // M = [[x,1],[1,x]], right-hand side (1,1).
    // adj(M) M = (x²-1) I, with transformed right sides x-1.
    let mut c = proof(
        &["x", "y", "z"],
        program(vec![
            x(),
            var("y"),
            var("z"),
            n("1"),
            apply(Op::Multiply, &[0, 1]),
            apply(Op::Add, &[4, 2]),
            apply(Op::Equal, &[5, 3]),
            apply(Op::Multiply, &[0, 2]),
            apply(Op::Add, &[1, 7]),
            apply(Op::Equal, &[8, 3]),
            apply(Op::System, &[6, 9]),
        ]),
        vec![],
        witness(&["-1", "0", "1"], &["-1", "1"]),
    );
    let t = vec!["0".into(), "1".into()];
    let minus = vec!["-1".into()];
    c.block = Some(Block {
        rows: vec![0, 1],
        left: vec![vec![t.clone(), minus.clone()], vec![minus, t]],
        free: vec![2],
    });
    let mut child = branch(0, 0, "1", witness(&["1"], &[]));
    child.block = Some(Block {
        rows: vec![0],
        left: vec![vec![vec!["1".into()]]],
        free: vec![],
    });
    c.branches.push(child);
    c
}

#[test]
fn the_compatible_singular_point_needs_one_more_chart() -> Result {
    let c = pencil();
    let checked = replay(&c)?;
    let [base, line] = checked.charts.as_slice() else {
        return Err(CertError::IncompleteCasePartition);
    };
    assert_eq!(base.domain, [true, false, true, false, true]);
    assert_eq!(line.coordinate, Some(2));
    assert_eq!(line.domain, [true]);
    let data = serde_json::json!(&c).to_string();
    let parsed = section::decode(&data)?;
    section::verify(&c.request, &parsed, Limits::default())?;
    for mode in 0..11 {
        let mut bad = c.clone();
        let block = bad.block.as_mut().ok_or(CertError::InvalidTargetArity)?;
        match mode {
            0 => block.rows.swap(0, 1),
            1 => block.rows[0] = 1,
            2 => block.free.clear(),
            3 => block.free.push(1),
            4 => block.free[0] = 0,
            5 => block.left[1].clear(),
            6 => block.left[0][0].push("0".into()),
            7 => block.left[1][1][0] = "1".into(),
            8 => bad.branches.clear(),
            9 => bad.branches[0].block = None,
            _ => bad.block = None,
        }
        assert!(replay(&bad).is_err(), "mutation {mode}");
    }
    Ok(())
}

#[test]
fn multiplying_the_witness_cannot_erase_an_exception_before_cancellation() -> Result {
    let mut c = pencil();
    // Multiplying by x introduces another common zero even though all
    // regular quotients remain equal. Premises cannot hide that zero.
    let block = c.block.as_mut().ok_or(CertError::InvalidTargetArity)?;
    for weight in block.left.iter_mut().flatten() {
        weight.insert(0, "0".into());
    }
    c.witness = witness(&["0", "-1", "0", "1"], &["-1", "0", "1"]);
    c.request
        .assumptions
        .push(program(vec![x(), n("1"), apply(Op::Equal, &[0, 1])]));
    assert_eq!(replay(&c), Err(CertError::IncompleteCasePartition));
    Ok(())
}

#[test]
fn a_zero_multiplier_cannot_erase_a_source_pole_or_authorize_a_nonlinear_row() -> Result {
    let mut c = pencil();
    // A third row 0/(x-1) * y = 0 excludes x=1.
    let terms = &mut c.request.system.input.terms;
    terms.pop();
    terms.extend([
        n("0"),
        apply(Op::Subtract, &[0, 3]),
        apply(Op::Divide, &[10, 11]),
        apply(Op::Multiply, &[12, 1]),
        apply(Op::Equal, &[13, 10]),
        apply(Op::System, &[6, 9, 14]),
    ]);
    let b = c.block.as_mut().ok_or(CertError::InvalidTargetArity)?;
    b.rows.push(2);
    for row in &mut b.left {
        row.push(vec![]);
    }
    b.free.clear();
    c.branches.clear();
    assert_eq!(
        replay(&c)?.charts[0].domain,
        [true, false, true, false, true]
    );
    // Replace the source by y z = 0. Unit-vector samples alone could
    // mistake this product for the zero form.
    c.request.system.input.terms.truncate(11);
    c.request.system.input.terms.extend([
        apply(Op::Multiply, &[1, 2]),
        apply(Op::Equal, &[11, 10]),
        apply(Op::System, &[6, 9, 12]),
    ]);
    assert_eq!(replay(&c), Err(CertError::UnsupportedOperator));
    Ok(())
}

#[test]
fn an_empty_regular_chart_does_not_make_the_singular_proof_optional() -> Result {
    // x(x-1)=0, x(x-1)y + 0/(x-1)=0, z=0. Only the line at x=0
    // survives. Division cancels in the generic formula but not the source.
    let mut c = proof(
        &["x", "y", "z"],
        program(vec![
            x(),
            var("y"),
            var("z"),
            n("1"),
            n("0"),
            apply(Op::Subtract, &[0, 3]),
            apply(Op::Multiply, &[0, 5]),
            apply(Op::Equal, &[6, 4]),
            apply(Op::Divide, &[4, 5]),
            apply(Op::Multiply, &[6, 1]),
            apply(Op::Add, &[9, 8]),
            apply(Op::Equal, &[10, 4]),
            apply(Op::Equal, &[2, 4]),
            apply(Op::System, &[7, 11, 12]),
        ]),
        vec![],
        witness(&["0", "-1", "1"], &["0", "1"]),
    );
    c.claim = super::Claim::Real {
        decision: super::Decision::InconsistentAssumptions,
    };
    let one = vec!["1".into()];
    c.block = Some(Block {
        rows: vec![1, 2],
        left: vec![
            vec![one.clone(), vec![]],
            vec![vec![], vec!["0".into(), "-1".into(), "1".into()]],
        ],
        free: vec![1],
    });
    let mut child = branch(0, 0, "0", witness(&["1"], &[]));
    child.block = Some(Block {
        rows: vec![2],
        left: vec![vec![one]],
        free: vec![],
    });
    c.branches.push(child);
    let r = replay(&c)?;
    assert_eq!(r.charts.len(), 2);
    assert!(r.charts[0].domain.iter().all(|v| !*v));
    assert_eq!(r.charts[1].coordinate, Some(1));
    assert_eq!(r.charts[1].domain, [true]);
    c.branches.clear();
    assert_eq!(replay(&c), Err(CertError::IncompleteCasePartition));
    Ok(())
}
