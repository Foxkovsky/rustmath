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
    Binding {
        row,
        target: Side::Left,
    }
}
fn proof(names: &[&str], input: Program, bindings: Vec<Binding>, witness: Witness) -> Certificate {
    Certificate {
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
fn check(c: &Certificate) -> Result<section::Report> {
    section::verify(&c.request, c, Limits::default())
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
            Binding {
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
            0 => bindings[0].row = usize::MAX,
            1 => bindings[3].target = Side::Left,
            2 => bindings.swap(0, 2),
            3 => {
                bindings.pop();
            }
            4 => *coordinate = usize::MAX,
            5 => *coordinate = 1,
            6 => bindings[1] = bindings[0],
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
