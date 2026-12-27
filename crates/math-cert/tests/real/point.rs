use super::*;
use image::Report::{OutsideAssumptions, Undefined, Value};

fn check(x: Point, terms: Vec<Term>, report: image::Report) -> image::Certificate {
    image::Certificate {
        version: VERSION,
        request: image::Request {
            question: query(Goal::Sign, vec![program(terms)]),
            argument: x,
        },
        report,
    }
}

fn accept(c: &image::Certificate) -> Result {
    image::verify(&c.request, c, Limits::default())
}

fn root() -> Point {
    // (x²-2)(x-3)
    bracket("1", "2", &["6", "-2", "-3", "1"])
}

#[test]
fn an_unselected_pole_does_not_forbid_evaluation() -> Result {
    let mut c = check(
        root(),
        vec![
            x(),
            n("3"),
            apply(Op::Subtract, &[0, 1]),
            n("1"),
            apply(Op::Divide, &[3, 2]),
        ],
        Value {
            value: bracket("-1", "-1/2", &["1/7", "6/7", "1"]),
        },
    );
    accept(&c)?;
    c.report = Undefined;
    assert_eq!(accept(&c), Err(CertError::ConclusionMismatch));
    c.report = Value {
        value: bracket("-1/2", "0", &["1/7", "6/7", "1"]),
    };
    assert!(accept(&c).is_err());
    c.report = Value {
        value: bracket("-1", "-1/2", &["2/3", "1"]),
    };
    assert!(accept(&c).is_err());
    Ok(())
}

#[test]
fn local_vanishing_and_strict_intermediate_domain() -> Result {
    let mut terms = vec![
        x(),
        n("2"),
        apply(Op::Power, &[0, 1]),
        apply(Op::Subtract, &[2, 1]),
    ];
    let mut c = check(
        root(),
        terms.clone(),
        Value {
            value: rational("0"),
        },
    );
    accept(&c)?;
    terms.extend([
        n("1"),
        apply(Op::Divide, &[4, 3]),
        apply(Op::Negate, &[4]),
        apply(Op::Power, &[5, 6]),
    ]);
    c.request.question.inputs = vec![program(terms)];
    assert!(accept(&c).is_err());
    c.report = Undefined;
    accept(&c)?;
    c.request
        .question
        .assumptions
        .push(program(vec![x(), n("0"), apply(Op::Less, &[0, 1])]));
    assert!(accept(&c).is_err());
    c.report = OutsideAssumptions;
    accept(&c)
}

#[test]
fn the_branch_and_denominator_sign_matter() -> Result {
    let p = &["-2", "0", "1"];
    let mut c = check(
        root(),
        vec![
            x(),
            n("1"),
            apply(Op::Negate, &[1]),
            apply(Op::Divide, &[0, 2]),
        ],
        Value {
            value: bracket("-2", "-1", p),
        },
    );
    accept(&c)?;
    c.report = Value {
        value: bracket("1", "2", p),
    };
    assert!(accept(&c).is_err());
    let mut c = check(
        rational("1"),
        vec![x()],
        Value {
            value: bracket("0", "3/2", &["2", "-3", "1"]),
        },
    );
    accept(&c)?;
    c.report = Value {
        value: bracket("1", "3", &["2", "-3", "1"]),
    };
    assert!(accept(&c).is_err());
    Ok(())
}

#[test]
fn isolation_rejects_repeated_hidden_and_endpoint_roots() {
    for arg in [
        bracket("0", "4", &["-6", "11", "-6", "1"]),
        bracket("0", "2", &["-1", "3", "-3", "1"]),
        bracket("1", "3", &["2", "-3", "1"]),
        bracket("2", "1", &["-2", "0", "1"]),
        bracket("1", "2", &["-4", "0", "2"]),
        rational("2/2"),
    ] {
        let mut c = check(
            arg.clone(),
            vec![n("1")],
            Value {
                value: rational("1"),
            },
        );
        assert!(accept(&c).is_err());
        c.request.argument = rational("0");
        c.report = Value { value: arg };
        assert!(accept(&c).is_err());
    }
}

#[test]
fn tarski_queries_omit_zero_signs_separately_at_both_ends() -> Result {
    for (lo, hi, k, op, relation) in [
        ("-2", "-1", "2", Op::Add, Op::Less),
        ("1", "2", "2", Op::Subtract, Op::Greater),
        ("-2", "0", "1", Op::Subtract, Op::Less),
        ("0", "2", "1", Op::Subtract, Op::Equal),
    ] {
        let arg = bracket(lo, hi, &[&format!("-{k}"), "0", "1"]);
        let mut c = check(
            arg,
            vec![n("7")],
            Value {
                value: rational("7"),
            },
        );
        c.request.question.assumptions.push(program(vec![
            x(),
            n("1"),
            apply(op, &[0, 1]),
            n("0"),
            apply(relation, &[2, 3]),
        ]));
        accept(&c)?;
        c.report = OutsideAssumptions;
        assert!(accept(&c).is_err());
    }
    Ok(())
}

#[test]
fn replay_binds_argument_program_budget_and_wire() -> Result {
    let c = check(root(), vec![x()], Value { value: root() });
    accept(&c)?;
    let mut expected = c.request.clone();
    expected.argument = rational("1");
    assert_eq!(
        image::verify(&expected, &c, Limits::default()),
        Err(CertError::ClaimMismatch)
    );
    assert!(
        image::verify(
            &c.request,
            &c,
            Limits {
                operations: 15,
                ..Limits::default()
            }
        )
        .is_err()
    );
    let wire = serde_json::to_string(&c).map_err(|_| CertError::RouteMismatch)?;
    assert_eq!(image::decode(&wire)?, c);
    assert!(image::decode(&wire.replace("\"version\":2", "\"version\":2,\"other\":true")).is_err());
    Ok(())
}

#[test]
fn argument_construction_never_cancels_variable_denominators() -> Result {
    use image::Argument::{Rational, Root, SquareRoot};
    let bind = |arg| image::describe_with(&arg, Limits::default(), &mut |_, _| Ok(()));
    let t = Term::Variable { name: "t".into() };
    let described = |terms| Root {
        polynomial: program(terms),
        lower: program(vec![n("0")]),
        upper: program(vec![n("2")]),
    };
    let linear = described(vec![
        t.clone(),
        n("2"),
        apply(Op::Multiply, &[1, 0]),
        apply(Op::Subtract, &[2, 1]),
    ]);
    assert_eq!(bind(linear)?, bracket("0", "2", &["-1", "1"]));
    let hole = described(vec![
        t.clone(),
        n("1"),
        apply(Op::Subtract, &[0, 1]),
        n("2"),
        apply(Op::Power, &[2, 3]),
        apply(Op::Divide, &[4, 2]),
    ]);
    assert!(bind(hole).is_err());
    assert!(bind(Rational(program(vec![t]))).is_err());
    let root = |radicand, negative| SquareRoot {
        radicand: program(radicand),
        negative,
    };
    assert_eq!(
        bind(root(vec![n("2")], true))?,
        bracket("-3", "0", &["-2", "0", "1"])
    );
    assert_eq!(
        bind(root(vec![n("2")], false))?,
        bracket("0", "3", &["-2", "0", "1"])
    );
    assert_eq!(bind(root(vec![n("0")], true))?, rational("0"));
    assert!(bind(root(vec![n("1"), apply(Op::Negate, &[0])], false)).is_err());
    assert!(bind(Rational(program(vec![n("0"), apply(Op::Divide, &[0, 0])]))).is_err());
    Ok(())
}
