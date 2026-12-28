//! Handwritten section evidence, without the parser or the search library.
use super::{
    Decision, Goal, Limits, Mode, Op, Program, Result, Term, VERSION, Witness, apply, n, program,
    witness, x,
};
use math_cert::{
    CertError, linear,
    real::section::{self, Binding, Certificate, Claim, Outcome, Projection, Request, Side, Task},
};

fn var(name: &str) -> Term {
    Term::Variable { name: name.into() }
}
fn left(row: usize) -> Binding {
    Binding::Explicit {
        row,
        target: Side::Left,
    }
}
fn proof(names: &[&str], input: Program, bindings: Vec<Binding>, witness: Witness) -> Certificate {
    Certificate {
        block: None,
        splits: Vec::new(),
        branches: Vec::new(),
        version: VERSION,
        request: Request {
            system: linear::Request {
                mode: Mode::School,
                variables: names.iter().map(|s| s.to_string()).collect(),
                input,
            },
            assumptions: vec![],
            task: Task::Real { goal: Goal::Sign },
            inputs: vec![program(vec![n("1")])],
        },
        projection: Projection::Graph {
            coordinate: 0,
            bindings,
        },
        witness,
        claim: Claim::Real {
            decision: Decision::Established,
        },
    }
}
fn check(c: &Certificate) -> Result<section::Chart> {
    let mut result = section::verify(&c.request, c, Limits::default())?;
    assert_eq!(result.charts.len(), 1);
    result.charts.pop().ok_or(CertError::InvalidTargetArity)
}

// y = 1/(x-1), z = x/(x-1), w = y/z, v = 1/w. The order of rows,
// order of instructions and order of definitions are all different.
fn inverses() -> Certificate {
    let terms = vec![
        x(),
        var("v"),
        var("w"),
        var("y"),
        var("z"),
        n("1"), // 0..5
        apply(Op::Divide, &[5, 2]),
        apply(Op::Equal, &[6, 1]), // 6,7
        apply(Op::Divide, &[3, 4]),
        apply(Op::Equal, &[2, 8]), // 8,9
        apply(Op::Subtract, &[0, 5]),
        apply(Op::Divide, &[5, 10]),
        apply(Op::Equal, &[3, 11]), //10..12
        apply(Op::Divide, &[0, 10]),
        apply(Op::Equal, &[4, 13]), //13,14
        apply(Op::System, &[7, 9, 12, 14]),
    ];
    proof(
        &["x", "y", "z", "w", "v"],
        program(terms),
        vec![
            left(2),
            left(3),
            left(1),
            Binding::Explicit {
                row: 0,
                target: Side::Right,
            },
        ],
        witness(&["0", "-1", "1"], &["0", "1"]),
    )
}

#[test]
fn all_bindings_restrict_unused_outputs_and_comparisons() -> Result {
    let mut c = inverses();
    let expected = [true, false, true, false, true];
    assert_eq!(check(&c)?.domain, expected);
    c.request.task = Task::Real { goal: Goal::Strict };
    c.request.inputs = vec![program(vec![var("v")]), program(vec![x()])];
    let report = check(&section::decode(
        &serde_json::to_string(&c).map_err(|_| CertError::RouteMismatch)?,
    )?)?;
    assert_eq!(report.domain, expected);
    let Outcome::Real(r) = report.outcome else {
        return Err(CertError::RouteMismatch);
    };
    assert_eq!(r.decision, Decision::Established);
    assert_eq!(
        r.cells.iter().map(|p| p.admitted).collect::<Vec<_>>(),
        expected
    );
    c.witness = witness(&["0", "1"], &["0"]);
    assert!(check(&c).is_err());
    c.witness = witness(&["-1", "1"], &["1"]);
    assert!(check(&c).is_err());
    Ok(())
}

#[test]
fn residual_equations_can_pin_or_exclude_a_parameter() -> Result {
    let mut c = inverses();
    let terms = &mut c.request.system.input.terms;
    terms.pop();
    terms.extend([
        n("2"),
        apply(Op::Equal, &[4, 15]),
        apply(Op::System, &[7, 9, 12, 14, 16]),
    ]);
    assert!(check(&c).is_err());
    c.witness = witness(&["0", "2", "-3", "1"], &["0", "1", "2"]);
    assert_eq!(
        check(&c)?.domain,
        [false, false, false, false, false, true, false]
    );
    c.request.system.input.terms[15] = n("0");
    assert!(check(&c).is_err());
    c.claim = Claim::Real {
        decision: Decision::InconsistentAssumptions,
    };
    assert!(check(&c)?.domain.iter().all(|x| !*x));
    Ok(())
}

#[test]
fn reject_tampered_bindings_and_invalid_programs() -> Result {
    for mutate in 0..12 {
        let mut c = inverses();
        let Projection::Graph {
            coordinate,
            bindings,
        } = &mut c.projection
        else {
            return Err(CertError::RouteMismatch);
        };
        match mutate {
            0 => bindings[0] = left(usize::MAX),
            1 => bindings[3] = left(3),
            2 => bindings.swap(0, 2),
            3 => {
                bindings.pop();
            }
            4 => *coordinate = usize::MAX,
            5 => *coordinate = 1,
            6 => bindings[1] = bindings[0].clone(),
            7 => c.request.system.variables[0] = "w".into(),
            8 => c.request.system.input.terms[10] = apply(Op::Subtract, &[11, 0]),
            9 => c.request.system.input.terms[15] = apply(Op::System, &[7, 9, 12]),
            10 => c.request.system.input.terms[4] = var("unknown"),
            _ => c.request.system.input.terms[12] = apply(Op::NotEqual, &[3, 11]),
        }
        assert!(check(&c).is_err(), "mutation {mutate}");
    }
    Ok(())
}

#[test]
fn zero_multiplication_cannot_hide_a_later_coordinate() {
    // y = 0*z and z = y + 1 have a solution, but neither binding order works.
    let input = program(vec![
        var("y"),
        var("z"),
        n("0"),
        n("1"),
        apply(Op::Multiply, &[2, 1]),
        apply(Op::Equal, &[0, 4]),
        apply(Op::Add, &[0, 3]),
        apply(Op::Equal, &[1, 6]),
        apply(Op::System, &[5, 7]),
    ]);
    for bindings in [vec![left(0), left(1)], vec![left(1), left(0)]] {
        assert!(
            check(&proof(
                &["x", "y", "z"],
                input.clone(),
                bindings,
                witness(&["1"], &[])
            ))
            .is_err()
        );
    }
}

#[test]
fn budget_exhaustion_cannot_be_used_as_an_empty_domain() {
    let c = inverses();
    for limits in [
        Limits {
            bytes: 1,
            ..Limits::default()
        },
        Limits {
            operations: 1,
            ..Limits::default()
        },
    ] {
        assert!(matches!(
            section::verify(&c.request, &c, limits),
            Err(CertError::BudgetExceeded(_))
        ));
    }
}

// The individual projections x(y-1)=0 and (x-1)(y-1)=0 are both
// insufficient. Their joint leading norm is 2x²-2x+1.
fn joint() -> Certificate {
    let input = program(vec![
        x(),
        var("y"),
        n("1"),
        n("0"),
        apply(Op::Subtract, &[1, 2]),
        apply(Op::Subtract, &[0, 2]),
        apply(Op::Multiply, &[0, 4]),
        apply(Op::Multiply, &[5, 4]),
        apply(Op::Equal, &[6, 3]),
        apply(Op::Equal, &[7, 3]),
        apply(Op::System, &[8, 9]),
    ]);
    proof(
        &["x", "y"],
        input,
        vec![Binding::Linear {
            column: 1,
            rows: vec![0, 1],
        }],
        witness(&["1/2", "-1", "1"], &[]),
    )
}

#[test]
fn no_free_fiber_can_be_hidden_by_the_proposed_basis_or_by_division() -> Result {
    let c = joint();
    assert_eq!(check(&c)?.domain, [true]);
    for (column, rows) in [
        (1, vec![]),
        (0, vec![0, 1]),
        (2, vec![0, 1]),
        (1, vec![0, 0]),
        (1, vec![1, usize::MAX]),
        (1, vec![0, 1, 1]),
    ] {
        let mut bad = c.clone();
        bad.projection = Projection::Graph {
            coordinate: 0,
            bindings: vec![Binding::Linear { column, rows }],
        };
        assert!(check(&bad).is_err());
    }
    for (i, p, z) in [(0, "0", "0"), (1, "-1", "1")] {
        let mut bad = c.clone();
        bad.projection = Projection::Graph {
            coordinate: 0,
            bindings: vec![Binding::Linear {
                column: 1,
                rows: vec![i],
            }],
        };
        for grid in [witness(&["1"], &[]), witness(&[p, "1"], &[z])] {
            bad.witness = grid;
            assert_eq!(check(&bad), Err(CertError::IncompleteCasePartition));
        }
    }
    Ok(())
}

#[test]
fn interpolation_cannot_turn_products_or_missing_domain_points_into_affine_rows() {
    // At 0 and 1, y(y-1) looks like zero. Including y=0 as the second row
    // must not let a nonlinear or partial first row pass as a linear pivot.
    for op in [Op::Multiply, Op::Divide, Op::Power] {
        let input = program(vec![
            var("y"),
            n("1"),
            n("0"),
            apply(Op::Subtract, &[0, 1]),
            apply(op, &[0, 3]),
            apply(Op::Equal, &[4, 2]),
            apply(Op::Equal, &[0, 2]),
            apply(Op::System, &[5, 6]),
        ]);
        let c = proof(
            &["x", "y"],
            input,
            vec![Binding::Linear {
                column: 1,
                rows: vec![0, 1],
            }],
            witness(&["1"], &[]),
        );
        assert_eq!(check(&c), Err(CertError::UnsupportedOperator));
    }
}

#[test]
fn a_zero_slope_does_not_turn_an_identity_into_a_contradiction() -> Result {
    // (y-y) = x²+1 has no solutions. Its complex zeros need no grid cuts.
    let input = program(vec![
        var("y"),
        x(),
        n("1"),
        apply(Op::Subtract, &[0, 0]),
        apply(Op::Multiply, &[1, 1]),
        apply(Op::Add, &[4, 2]),
        apply(Op::Equal, &[3, 5]),
    ]);
    let mut c = proof(
        &["x", "y"],
        input,
        vec![Binding::Linear {
            column: 1,
            rows: vec![0],
        }],
        witness(&["1", "0", "1"], &[]),
    );
    c.claim = Claim::Real {
        decision: Decision::InconsistentAssumptions,
    };
    assert_eq!(check(&c)?.domain, [false]);
    c.request.system.input.terms[5] = apply(Op::Subtract, &[4, 2]);
    assert_eq!(check(&c), Err(CertError::IncompleteCasePartition));
    c.request.system.input = program(vec![var("y"), apply(Op::Equal, &[0, 0])]);
    assert_eq!(check(&c), Err(CertError::IncompleteCasePartition));
    Ok(())
}

#[test]
fn the_vertical_line_is_mandatory_even_if_the_question_does_not_read_y() -> Result {
    let c = proof(
        &["x", "y"],
        program(vec![
            x(),
            var("y"),
            apply(Op::Multiply, &[0, 1]),
            apply(Op::Equal, &[2, 0]),
        ]),
        vec![Binding::Linear {
            column: 1,
            rows: vec![0],
        }],
        witness(&["0", "1"], &["0"]),
    );
    assert_eq!(check(&c), Err(CertError::IncompleteCasePartition));
    let mut json = serde_json::json!(c);
    json["branches"] = serde_json::json!([{
        "parent":0,"binding":0,"choice":{"kind":"fiber","value":"0"},
        "witness":witness(&["1"],&[]),
        "claim":Claim::Real{decision:Decision::Established}
    }]);
    let expanded = section::decode(&json.to_string())?;
    section::verify(&c.request, &expanded, Limits::default())?;
    Ok(())
}

#[path = "cover.rs"]
mod cover;

#[path = "products.rs"]
mod products;

#[path = "plane.rs"]
mod plane;
