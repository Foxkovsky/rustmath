//! Handwritten plane identities. No producer, parser or interpolation.
use super::{
    CertError, Certificate, Limits, Op, Result, apply, check, n, program, proof, section, var,
    witness, x,
};
use section::{Block, Plane, Projection};

fn origin() -> Certificate {
    // x²=y²=0, t=x+y.  (t+2y)(t−y)²+(3t−2y)y²=t³.
    let mut c = proof(
        &["x", "y"],
        program(vec![
            x(),
            var("y"),
            n("2"),
            n("0"),
            apply(Op::Power, &[0, 2]),
            apply(Op::Power, &[1, 2]),
            apply(Op::Equal, &[4, 3]),
            apply(Op::Equal, &[5, 3]),
            apply(Op::System, &[6, 7]),
        ]),
        vec![],
        witness(&["0", "1"], &["0"]),
    );
    let t: Vec<String> = vec!["0".into(), "1".into()];
    c.projection = Projection::Plane {
        proof: Box::new(Plane {
            shear: 1,
            ordinate: vec![],
            eliminant: t.clone(),
            power: 2,
            eliminate: vec![
                vec![t, vec!["2".into()]],
                vec![vec!["0".into(), "3".into()], vec!["-2".into()]],
            ],
            recover: vec![vec![], vec![vec!["1".into()]]],
        }),
    };
    c
}

#[test]
fn the_only_real_point_has_a_multiple_fiber() -> Result {
    let c = origin();
    let r = check(&c)?;
    assert_eq!(r.domain, [false, true, false]);
    assert!(r.coordinate.is_none());
    let json = serde_json::to_string(&c).map_err(|_| CertError::RouteMismatch)?;
    assert_eq!(section::decode(&json)?, c);
    Ok(())
}

#[test]
fn neither_identity_nor_the_final_support_may_be_forged() -> Result {
    for case in 0..14 {
        let mut c = origin();
        let Projection::Plane { proof: p } = &mut c.projection else {
            return Err(CertError::RouteMismatch);
        };
        match case {
            0 => p.power = 1,
            1 => p.power = 0,
            2 => p.power = usize::MAX,
            3 => p.shear = 0,
            4 => p.eliminate[0].clear(),
            5 => p.eliminate = vec![vec![], vec![]],
            6 => p.recover[1].clear(),
            7 => p.ordinate = vec!["1".into()],
            8 => p.eliminant = vec!["1".into()],
            9 => p.eliminant = vec!["0".into(), "0".into(), "1".into()],
            10 => p.eliminate[1][1][0] = "-2/1".into(),
            11 => p.recover.push(vec![]),
            12 => {
                c.block = Some(Block {
                    rows: vec![],
                    left: vec![],
                    free: vec![],
                })
            }
            _ => c.witness = witness(&["1"], &[]),
        }
        assert!(
            section::verify(&c.request, &c, Limits::default()).is_err(),
            "mutation {case}"
        );
    }
    Ok(())
}

#[test]
fn variable_denominators_and_zero_powers_cannot_hide_behind_zero() -> Result {
    for op in [Op::Power, Op::Divide] {
        let mut c = origin();
        // x²=y²=0 with 0*y^0 or 0/y in the first equation.
        let term = if op == Op::Power {
            apply(op, &[1, 3])
        } else {
            apply(op, &[3, 1])
        };
        c.request.system.input = program(vec![
            x(),
            var("y"),
            n("2"),
            n("0"),
            apply(Op::Power, &[0, 2]),
            apply(Op::Power, &[1, 2]),
            term,
            apply(Op::Multiply, &[3, 6]),
            apply(Op::Equal, &[4, 7]),
            apply(Op::Equal, &[5, 3]),
            apply(Op::System, &[8, 9]),
        ]);
        assert!(check(&c).is_err());
    }
    Ok(())
}
