use math_cert::CertError;
use math_cert::linear::{
    self, Certificate, Limits, Mode, Op, Program, Report, Request, Term, Witness,
};
use serde_json::json;

fn num(q: &str) -> Term {
    Term::Number { decimal: q.into() }
}
fn var(q: &str) -> Term {
    Term::Variable { name: q.into() }
}
fn apply(op: Op, args: &[u32]) -> Term {
    Term::Apply {
        op,
        args: args.to_vec(),
    }
}
fn values(q: &[&str]) -> Vec<String> {
    q.iter().map(|x| x.to_string()).collect()
}
fn line() -> Certificate {
    // x+2y=3, 2x+4y=6
    Certificate {
        version: linear::VERSION,
        request: Request {
            mode: Mode::School,
            variables: values(&["x", "y"]),
            input: Program {
                terms: vec![
                    num("1"),
                    num("2"),
                    num("3"),
                    num("4"),
                    num("6"),
                    apply(Op::List, &[0, 1, 2]),
                    apply(Op::List, &[1, 3, 4]),
                    apply(Op::Matrix, &[5, 6]),
                ],
            },
        },
        report: Report::Affine {
            origin: values(&["3", "0"]),
            directions: vec![values(&["-2", "1"])],
        },
        witness: Witness::PivotMinor {
            rows: vec![0],
            columns: vec![0],
            lu: vec![values(&["1"])],
        },
    }
}
fn valid(c: &Certificate) -> bool {
    linear::verify(&c.request, c, Limits::default()).is_ok()
}
fn invalid(edit: impl FnOnce(&mut Certificate)) {
    let mut c = line();
    edit(&mut c);
    assert!(!valid(&c));
}

#[test]
fn every_equation_and_every_free_direction_matters() {
    assert!(valid(&line()));
    invalid(|c| c.request.input.terms[4] = num("7"));
    invalid(|c| c.request.input.terms[3] = num("5"));
    invalid(|c| {
        c.report = Report::Affine {
            origin: values(&["2", "0"]),
            directions: vec![values(&["-2", "1"])],
        }
    });
    for directions in [
        vec![],
        vec![values(&["0", "0"])],
        vec![values(&["-1", "1"])],
        vec![values(&["-2", "1"]), values(&["-2", "1"])],
    ] {
        invalid(|c| {
            c.report = Report::Affine {
                origin: values(&["3", "0"]),
                directions,
            }
        });
    }
    invalid(|c| {
        c.witness = Witness::PivotMinor {
            rows: vec![1],
            columns: vec![0],
            lu: vec![values(&["1"])],
        }
    });
    invalid(|c| {
        c.witness = Witness::PivotMinor {
            rows: vec![0],
            columns: vec![0],
            lu: vec![values(&["2/2"])],
        }
    });
    invalid(|c| {
        c.witness = Witness::PivotMinor {
            rows: vec![usize::MAX],
            columns: vec![0],
            lu: vec![values(&["1"])],
        }
    });
    invalid(|c| {
        c.witness = Witness::PivotMinor {
            rows: vec![0],
            columns: vec![usize::MAX],
            lu: vec![values(&["1"])],
        }
    });
}

#[test]
fn a_solution_of_a_singular_system_is_not_a_uniqueness_proof() {
    for (rows, columns, lu) in [
        (
            vec![0, 1],
            vec![0, 1],
            vec![values(&["1", "2"]), values(&["2", "0"])],
        ),
        (
            vec![0, 1],
            vec![0, 1],
            vec![values(&["1", "0"]), values(&["0", "1"])],
        ),
        (
            vec![0, 0],
            vec![0, 1],
            vec![values(&["1", "2"]), values(&["1", "1"])],
        ),
        (
            vec![0, 1],
            vec![0, 0],
            vec![values(&["1", "2"]), values(&["2", "1"])],
        ),
    ] {
        invalid(|c| {
            c.witness = Witness::PivotMinor { rows, columns, lu };
            c.report = Report::Affine {
                origin: values(&["3", "0"]),
                directions: vec![],
            };
        });
    }
}

#[test]
fn a_separator_must_annihilate_all_columns_and_evaluate_to_one() {
    let mut c = line();
    c.report = Report::Empty;
    c.witness = Witness::Contradiction {
        weights: values(&["-2", "1"]),
    };
    assert!(!valid(&c));
    c.request.input.terms[4] = num("7");
    assert!(valid(&c));
    for v in [
        values(&["0", "0"]),
        values(&["1/3", "0"]),
        values(&["-4", "2"]),
        values(&["1"]),
    ] {
        c.witness = Witness::Contradiction { weights: v };
        assert!(!valid(&c));
    }
}

#[test]
fn question_shape_and_program_are_bound_to_the_claim() -> Result<(), Box<dyn std::error::Error>> {
    let c = line();
    let mut different = c.request.clone();
    different.variables.reverse();
    assert_eq!(
        linear::verify(&different, &c, Limits::default()),
        Err(CertError::ClaimMismatch)
    );
    different = c.request.clone();
    different.mode = Mode::Programmable;
    assert!(linear::verify(&different, &c, Limits::default()).is_err());
    invalid(|c| c.version += 1);
    invalid(|c| c.request.variables = values(&["x", "x"]));
    invalid(|c| c.request.variables = values(&["x"]));
    invalid(|c| c.request.input.terms[0] = var("x"));
    invalid(|c| c.request.input.terms[0] = apply(Op::Negate, &[2]));
    invalid(|c| c.request.input.terms[6] = apply(Op::List, &[1, 3]));
    invalid(|c| c.request.input.terms[5] = apply(Op::List, &[1, 1, 2]));
    invalid(|c| c.request.input.terms[0] = num("01"));
    let wire = serde_json::to_string(&c)?;
    assert_eq!(linear::decode(&wire), Ok(c.clone()));
    assert!(linear::decode(&wire.replacen('{', r#"{"version":2,"#, 1)).is_err());
    let mut json = serde_json::to_value(&c)?;
    json["report"]["other"] = json!(true);
    assert!(linear::decode(&json.to_string()).is_err());
    Ok(())
}

#[test]
fn equations_are_evaluated_independently_of_the_supplied_minor() {
    // 2 - 3(x-4) = 5
    let mut c = line();
    c.request.variables = values(&["x"]);
    c.request.input.terms = vec![
        num("2"),
        num("3"),
        var("x"),
        num("4"),
        apply(Op::Subtract, &[2, 3]),
        apply(Op::Multiply, &[1, 4]),
        apply(Op::Subtract, &[0, 5]),
        num("5"),
        apply(Op::Equal, &[6, 7]),
    ];
    c.report = Report::Affine {
        origin: values(&["3"]),
        directions: vec![],
    };
    c.witness = Witness::PivotMinor {
        rows: vec![0],
        columns: vec![0],
        lu: vec![values(&["-3"])],
    };
    assert!(valid(&c));
    c.request.input.terms[2] = var("y");
    assert!(!valid(&c));
    c.request.input.terms[2] = var("x");
    c.request.input.terms[5] = apply(Op::Divide, &[1, 4]);
    assert!(!valid(&c));
    c.request.input.terms[1] = var("x");
    c.request.input.terms[5] = apply(Op::Multiply, &[1, 4]);
    assert!(!valid(&c));
}

#[test]
fn dimensions_depth_and_callback_limits_fail_closed() {
    let c = line();
    for limits in [
        Limits {
            bytes: 8,
            ..Limits::default()
        },
        Limits {
            operations: 3,
            ..Limits::default()
        },
    ] {
        assert!(matches!(
            linear::verify(&c.request, &c, limits),
            Err(CertError::BudgetExceeded(_))
        ));
    }
    assert_eq!(
        linear::verify_with(&c.request, &c, Limits::default(), &mut |_, _| Err(
            CertError::BudgetExceeded("host")
        )),
        Err(CertError::BudgetExceeded("host"))
    );
}

#[test]
fn free_planes_and_constant_contradictions_have_distinct_evidence() {
    let mut c = line();
    c.request.input.terms = vec![num("0"), apply(Op::Equal, &[0, 0])];
    c.report = Report::Affine {
        origin: values(&["0", "0"]),
        directions: vec![values(&["1", "0"]), values(&["0", "1"])],
    };
    c.witness = Witness::PivotMinor {
        rows: vec![],
        columns: vec![],
        lu: vec![],
    };
    assert!(valid(&c));
    if let Report::Affine { directions, .. } = &mut c.report {
        directions.swap(0, 1);
    }
    assert!(!valid(&c));
    c.request.input.terms = vec![num("0"), num("2"), apply(Op::Equal, &[0, 1])];
    c.report = Report::Empty;
    c.witness = Witness::Contradiction {
        weights: values(&["1/2"]),
    };
    assert!(valid(&c));
    c.request.input.terms[0] = var("y");
    assert!(!valid(&c));
}

#[test]
fn every_triangular_entry_is_bound_and_singular_factors_are_rejected() {
    let mut c = line();
    // In pivot order the coefficients are [2,4] and [1,3].
    c.request.input.terms[5] = apply(Op::List, &[0, 2, 2]);
    c.report = Report::Affine {
        origin: values(&["3", "0"]),
        directions: vec![],
    };
    let packed = vec![values(&["2", "4"]), values(&["1/2", "1"])];
    let minor = |lu| Witness::PivotMinor {
        rows: vec![1, 0],
        columns: vec![0, 1],
        lu,
    };
    c.witness = minor(packed.clone());
    assert!(valid(&c));
    for i in 0..2 {
        for j in 0..2 {
            let mut altered = packed.clone();
            altered[i][j] = "0".into();
            c.witness = minor(altered);
            assert!(!valid(&c));
        }
    }
    c.request.input.terms[5] = apply(Op::List, &[0, 1, 2]);
    c.witness = minor(vec![values(&["2", "4"]), values(&["1/2", "0"])]);
    assert!(!valid(&c));
    c.witness = Witness::PivotMinor {
        rows: vec![0, 0],
        columns: vec![0, 1],
        lu: packed,
    };
    assert!(!valid(&c));
}

#[test]
fn strict_subterms_are_checked_before_elimination() {
    let mut c = line();
    c.request.variables = values(&["x"]);
    c.witness = Witness::PivotMinor {
        rows: vec![],
        columns: vec![],
        lu: vec![],
    };
    c.report = Report::Affine {
        origin: values(&["0"]),
        directions: vec![values(&["1"])],
    };
    // 0*(1/x)=0 must never become true at 0.
    c.request.input.terms = vec![
        num("0"),
        num("1"),
        var("x"),
        apply(Op::Divide, &[1, 2]),
        apply(Op::Multiply, &[0, 3]),
        apply(Op::Equal, &[4, 0]),
        apply(Op::System, &[5, 5]),
    ];
    assert!(!valid(&c));
    c.request.input.terms[2] = num("0");
    assert!(!valid(&c));
    c.request.input.terms[2] = num("0.25");
    assert!(valid(&c));
    let limited = Limits {
        arithmetic: math_cert::Budget {
            max_depth: 4,
            ..Limits::default().arithmetic
        },
        ..Limits::default()
    };
    assert_eq!(
        linear::verify(&c.request, &c, limited),
        Err(CertError::BudgetExceeded("depth"))
    );
}

#[test]
fn a_long_shared_dag_is_processed_linearly_under_a_meter() {
    let mut c = line();
    c.request.variables = values(&["v"]);
    c.request.input.terms = vec![var("v")];
    for i in 0..90 {
        c.request.input.terms.push(apply(Op::Add, &[i, i]));
    }
    c.request.input.terms.push(apply(Op::Equal, &[90, 90]));
    c.witness = Witness::PivotMinor {
        rows: vec![],
        columns: vec![],
        lu: vec![],
    };
    c.report = Report::Affine {
        origin: values(&["0"]),
        directions: vec![values(&["1"])],
    };
    assert!(valid(&c));
    let limits = Limits {
        operations: 2000,
        bytes: 48000,
        ..Limits::default()
    };
    assert!(linear::verify(&c.request, &c, limits).is_ok());
    let limited = Limits {
        arithmetic: math_cert::Budget {
            max_int_bits: 90,
            ..limits.arithmetic
        },
        ..limits
    };
    assert!(matches!(
        linear::verify(&c.request, &c, limited),
        Err(CertError::BudgetExceeded(_))
    ));
}

#[test]
fn unused_strict_scalar_arguments_must_still_be_total() {
    let mut c = line();
    c.request.variables = values(&["x"]);
    c.witness = Witness::PivotMinor {
        rows: vec![0],
        columns: vec![0],
        lu: vec![values(&["1"])],
    };
    c.report = Report::Affine {
        origin: values(&["0"]),
        directions: vec![],
    };
    c.request.input.terms = vec![
        var("x"),
        num("1"),
        num("0"),
        apply(Op::Multiply, &[1, 0]),
        apply(Op::Require, &[2, 3, 2]),
        apply(Op::Equal, &[0, 4]),
    ];
    assert!(valid(&c));
    c.request.input.terms[3] = apply(Op::Divide, &[1, 0]);
    assert!(!valid(&c));
    c.request.input.terms[3] = apply(Op::Equal, &[1, 0]);
    assert!(!valid(&c));
}
