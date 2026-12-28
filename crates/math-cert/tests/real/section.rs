//! Handwritten evidence for x + y = 1 with coordinate y.
use super::{Result, apply, n, program, rational, witness, x};
use math_cert::{
    CertError, linear,
    real::{
        self, Decision, Goal, Limits, Mode, Op, Term,
        bounds::{Claim as Range, Limit},
        section::{self, Certificate, Claim, Outcome, Projection, Request, Task},
    },
};

fn y() -> Term {
    Term::Variable { name: "y".into() }
}

fn line() -> Certificate {
    let system = linear::Request {
        mode: Mode::School,
        variables: vec!["x".into(), "y".into()],
        input: program(vec![
            x(),
            y(),
            apply(Op::Add, &[0, 1]),
            n("1"),
            apply(Op::Equal, &[2, 3]),
        ]),
    };
    let request = Request {
        system,
        assumptions: vec![
            program(vec![x(), n("0"), apply(Op::GreaterEqual, &[0, 1])]),
            program(vec![y(), n("0"), apply(Op::GreaterEqual, &[0, 1])]),
        ],
        task: Task::Bounds,
        inputs: vec![program(vec![x(), y(), apply(Op::Multiply, &[0, 1])])],
    };
    Certificate {
        block: None,
        splits: Vec::new(),
        branches: Vec::new(),
        version: real::VERSION,
        request,
        projection: Projection::Affine {
            space: linear::Report::Affine {
                origin: vec!["1".into(), "0".into()],
                directions: vec![vec!["-1".into(), "1".into()]],
            },
            rank: linear::Witness::PivotMinor {
                rows: vec![0],
                columns: vec![0],
                lu: vec![vec!["1".into()]],
            },
        },
        witness: witness(&["0", "1/2", "-3/2", "1"], &["0", "1/2", "1"]),
        claim: Claim::Bounds {
            range: Range::Nonempty {
                infimum: Limit::Finite {
                    value: rational("0"),
                },
                supremum: Limit::Finite {
                    value: rational("1/4"),
                },
            },
        },
    }
}

fn affine(c: &mut Certificate) -> Result<(&mut linear::Report, &mut linear::Witness)> {
    match &mut c.projection {
        Projection::Affine { space, rank } => Ok((space, rank)),
        Projection::Graph { .. } | Projection::Plane { .. } => Err(CertError::RouteMismatch),
    }
}

fn replay(c: &Certificate) -> Result<section::Chart> {
    let mut result = section::verify(&c.request, c, Limits::default())?;
    assert_eq!(result.charts.len(), 1);
    result.charts.pop().ok_or(CertError::InvalidTargetArity)
}

#[test]
fn the_two_endpoints_are_minimizers_and_a_deleted_vertex_is_only_a_limit() -> Result {
    let mut c = line();
    let result = replay(&c)?;
    assert_eq!(result.coordinate, Some(1));
    let Outcome::Bounds(first) = result.outcome else {
        return Err(CertError::RouteMismatch);
    };
    assert_eq!(first.minima, [1, 5]);
    assert_eq!(first.maxima, [3]);
    let original = c.request.clone();
    c.request
        .assumptions
        .push(program(vec![x(), y(), apply(Op::NotEqual, &[0, 1])]));
    assert_eq!(
        section::verify(&original, &c, Limits::default()),
        Err(CertError::ClaimMismatch)
    );
    let Outcome::Bounds(removed) = replay(&c)?.outcome else {
        return Err(CertError::RouteMismatch);
    };
    assert!(removed.maxima.is_empty());
    assert_eq!(removed.minima, [1, 5]);
    c.request.assumptions.remove(0);
    assert!(replay(&c).is_err());
    Ok(())
}

#[test]
fn the_rank_proof_and_original_objective_are_both_essential() -> Result {
    let mut c = line();
    let json = serde_json::to_string(&c).map_err(|_| CertError::RouteMismatch)?;
    assert_eq!(section::decode(&json)?, c);
    assert!(
        section::decode(&json.replace("\"version\":2", "\"version\":2,\"version\":2")).is_err()
    );
    let original = c.request.clone();
    c.request.system.variables.reverse();
    assert_eq!(
        section::verify(&original, &c, Limits::default()),
        Err(CertError::ClaimMismatch)
    );
    c = line();
    c.request.inputs[0].terms[0] = Term::Variable { name: "z".into() };
    assert!(replay(&c).is_err());
    c = line();
    c.witness = witness(&["0", "-1", "1"], &["0", "1"]);
    assert!(replay(&c).is_err());
    c = line();
    if let linear::Report::Affine { directions, .. } = affine(&mut c)?.0 {
        directions[0][0] = "1".into();
    }
    assert!(replay(&c).is_err());
    c = line();
    c.claim = Claim::Bounds {
        range: Range::Empty,
    };
    assert!(replay(&c).is_err());
    // x+y−1 vanishes on the whole line.
    c.request.inputs = vec![program(vec![
        x(),
        y(),
        apply(Op::Add, &[0, 1]),
        n("1"),
        apply(Op::Subtract, &[2, 3]),
        apply(Op::Divide, &[4, 4]),
    ])];
    replay(&c)?;
    Ok(())
}

#[test]
fn strict_division_exposes_the_missing_point_on_the_original_line() -> Result {
    let mut c = line();
    c.request.assumptions.clear();
    c.request.inputs = vec![
        program(vec![x(), apply(Op::Divide, &[0, 0])]),
        program(vec![n("1")]),
    ];
    c.request.task = Task::Real { goal: Goal::Strict };
    c.witness = witness(&["-1", "1"], &["1"]);
    assert!(replay(&c).is_err());
    c.claim = Claim::Real {
        decision: Decision::Established,
    };
    assert!(replay(&c).is_err());
    c.claim = Claim::Real {
        decision: Decision::Counterexample { cell: 1 },
    };
    replay(&c)?;
    c.request.task = Task::Real { goal: Goal::Common };
    assert!(replay(&c).is_err());
    c.claim = Claim::Real {
        decision: Decision::Established,
    };
    replay(&c)?;
    c.request.task = Task::Real {
        goal: Goal::Derivative,
    };
    assert!(replay(&c).is_err());
    Ok(())
}

#[test]
fn a_point_is_restricted_to_its_first_coordinate_and_no_others() -> Result {
    let mut c = line();
    c.request.system.variables.pop();
    c.request.system.input = program(vec![x(), n("3"), apply(Op::Equal, &[0, 1])]);
    c.request.assumptions.clear();
    c.request.inputs = vec![program(vec![x(), apply(Op::Divide, &[0, 0])])];
    *affine(&mut c)?.0 = linear::Report::Affine {
        origin: vec!["3".into()],
        directions: vec![],
    };
    c.witness = witness(&["-3", "1"], &["3"]);
    let one = Limit::Finite {
        value: rational("1"),
    };
    c.claim = Claim::Bounds {
        range: Range::Nonempty {
            infimum: one.clone(),
            supremum: one,
        },
    };
    let Outcome::Bounds(r) = replay(&c)?.outcome else {
        return Err(CertError::RouteMismatch);
    };
    assert_eq!(r.minima, [1]);
    assert_eq!(r.maxima, [1]);
    c.witness = witness(&["1"], &[]);
    assert!(replay(&c).is_err());
    // x−x=1 is inconsistent. No dummy evaluation may be reported.
    c.request.system.input = program(vec![
        x(),
        apply(Op::Subtract, &[0, 0]),
        n("1"),
        apply(Op::Equal, &[1, 2]),
    ]);
    *affine(&mut c)?.0 = linear::Report::Empty;
    *affine(&mut c)?.1 = linear::Witness::Contradiction {
        weights: vec!["1".into()],
    };
    assert!(replay(&c).is_err());
    c.claim = Claim::Bounds {
        range: Range::Empty,
    };
    replay(&c)?;
    c.request.system.input.terms[2] = n("0");
    assert!(replay(&c).is_err());
    Ok(())
}

#[test]
fn a_true_plane_cannot_be_projected_to_a_single_unchecked_line() -> Result {
    let mut c = line();
    c.request.system.input = program(vec![x(), apply(Op::Equal, &[0, 0])]);
    *affine(&mut c)?.1 = linear::Witness::PivotMinor {
        rows: vec![],
        columns: vec![],
        lu: vec![],
    };
    *affine(&mut c)?.0 = linear::Report::Affine {
        origin: vec!["0".into(), "0".into()],
        directions: vec![vec!["1".into(), "0".into()], vec!["0".into(), "1".into()]],
    };
    let system = linear::Certificate {
        version: linear::VERSION,
        request: c.request.system.clone(),
        report: affine(&mut c)?.0.clone(),
        witness: affine(&mut c)?.1.clone(),
    };
    linear::verify(&system.request, &system, Limits::default())?;
    assert_eq!(replay(&c), Err(CertError::InvalidTargetArity));
    Ok(())
}

#[test]
fn one_meter_spans_rank_and_real_replay() -> Result {
    let c = line();
    let (mut work, mut memory) = (0, 0);
    section::verify_with(&c.request, &c, Limits::default(), &mut |n, b| {
        work += n;
        memory += b;
        Ok(())
    })?;
    let exact = Limits {
        operations: work,
        bytes: memory,
        ..Limits::default()
    };
    section::verify(&c.request, &c, exact)?;
    for short in [
        Limits {
            operations: work - 1,
            ..exact
        },
        Limits {
            bytes: memory - 1,
            ..exact
        },
    ] {
        assert!(matches!(
            section::verify(&c.request, &c, short),
            Err(CertError::BudgetExceeded(_))
        ));
    }
    Ok(())
}
