use super::*;
use bounds::{
    Claim::{Empty, Nonempty},
    Limit::{Finite, Unbounded},
};

fn proof_for(terms: Vec<Term>, basis: &[&str], points: &[&str]) -> bounds::Certificate {
    bounds::Certificate {
        version: VERSION,
        request: query(Goal::Sign, vec![program(terms)]),
        witness: witness(basis, points),
        claim: Empty,
    }
}

fn accept(c: &bounds::Certificate) -> Result<bounds::Report> {
    bounds::verify(&c.request, c, Limits::default())
}

fn at(q: &str) -> bounds::Limit {
    Finite { value: rational(q) }
}

#[test]
fn sharp_does_not_mean_attained_and_a_valid_inequality_can_be_loose() -> Result {
    // 1/x on (0,+∞). The pole has just one reachable side.
    let mut c = proof_for(
        vec![n("1"), x(), apply(Op::Divide, &[0, 1])],
        &["0", "1"],
        &["0"],
    );
    c.request
        .assumptions
        .push(program(vec![x(), n("0"), apply(Op::Greater, &[0, 1])]));
    for infimum in [Unbounded, at("-1"), at("1")] {
        c.claim = Nonempty {
            infimum,
            supremum: Unbounded,
        };
        assert_eq!(accept(&c), Err(CertError::ConclusionMismatch));
    }
    c.claim = Nonempty {
        infimum: at("0"),
        supremum: Unbounded,
    };
    let r = accept(&c)?;
    assert!(r.minima.is_empty() && r.maxima.is_empty());
    c.request.assumptions.clear();
    assert!(accept(&c).is_err());
    c.claim = Nonempty {
        infimum: Unbounded,
        supremum: Unbounded,
    };
    accept(&c)?;
    Ok(())
}

#[test]
fn a_deleted_endpoint_does_not_rule_out_another_maximizer() -> Result {
    // x², with x=1 deleted, restricted by x(x-1)(x+1) <= 0 and x >= -1,
    // also excluding 0. Only {-1} ∪ (0,1) remains.
    let mut c = proof_for(
        vec![
            x(),
            n("1"),
            apply(Op::Subtract, &[0, 1]),
            apply(Op::Multiply, &[0, 0]),
            apply(Op::Multiply, &[2, 3]),
            apply(Op::Divide, &[4, 2]),
        ],
        &["0", "-1", "0", "1"],
        &["-1", "0", "1"],
    );
    c.request.assumptions = vec![
        program(vec![
            x(),
            apply(Op::Multiply, &[0, 0]),
            n("1"),
            apply(Op::Subtract, &[1, 2]),
            apply(Op::Multiply, &[0, 3]),
            n("0"),
            apply(Op::LessEqual, &[4, 5]),
        ]),
        program(vec![x(), n("0"), apply(Op::NotEqual, &[0, 1])]),
        program(vec![
            x(),
            n("1"),
            apply(Op::Negate, &[1]),
            apply(Op::GreaterEqual, &[0, 2]),
        ]),
    ];
    c.claim = Nonempty {
        infimum: at("0"),
        supremum: at("1"),
    };
    let r = accept(&c)?;
    assert!(r.minima.is_empty());
    assert_eq!(r.maxima, [1]);
    c.request.assumptions[2] = program(vec![x(), n("0"), apply(Op::Greater, &[0, 1])]);
    assert!(accept(&c)?.maxima.is_empty());
    Ok(())
}

#[test]
fn both_bounds_need_the_sign_of_the_cleared_denominator() -> Result {
    // Two isolated points, -2 and -1. Both images lie in both root boxes.
    let mut c = proof_for(
        vec![n("1"), x(), apply(Op::Divide, &[0, 1])],
        &["0", "2", "3", "1"],
        &["-2", "-1", "0"],
    );
    c.request.assumptions.push(program(vec![
        x(),
        n("1"),
        n("2"),
        apply(Op::Add, &[0, 1]),
        apply(Op::Add, &[0, 2]),
        apply(Op::Multiply, &[3, 4]),
        n("0"),
        apply(Op::Equal, &[5, 6]),
    ]));
    let root = |q| Finite {
        value: bracket("-2", "0", &[q, "0", "0", "1"]),
    };
    c.claim = Nonempty {
        infimum: root("1"),
        supremum: root("1/8"),
    };
    let r = accept(&c)?;
    assert_eq!(r.minima, [3]);
    assert_eq!(r.maxima, [1]);
    c.claim = Nonempty {
        infimum: root("1/8"),
        supremum: root("1"),
    };
    assert!(accept(&c).is_err());
    Ok(())
}

#[test]
fn a_constant_attains_both_bounds_on_every_admissible_cell() -> Result {
    let mut c = proof_for(
        vec![x(), apply(Op::Divide, &[0, 0])],
        &["0", "-1", "1"],
        &["0", "1"],
    );
    assert!(accept(&c).is_err());
    c.claim = Nonempty {
        infimum: at("1"),
        supremum: at("1"),
    };
    let r = accept(&c)?;
    assert_eq!(r.minima, [0, 2, 3, 4]);
    assert_eq!(r.minima, r.maxima);
    c.request
        .assumptions
        .push(program(vec![x(), n("0"), apply(Op::Equal, &[0, 1])]));
    assert!(accept(&c).is_err());
    c.claim = Empty;
    let r = accept(&c)?;
    assert!(r.minima.is_empty() && r.maxima.is_empty());
    Ok(())
}

#[test]
fn replay_binds_the_original_statement_and_forbids_supplying_winners() -> Result {
    let mut c = proof_for(vec![x(), apply(Op::Multiply, &[0, 0])], &["0", "1"], &["0"]);
    c.claim = Nonempty {
        infimum: at("0"),
        supremum: Unbounded,
    };
    assert_eq!(accept(&c)?.minima, [1]);
    let wire = serde_json::to_string(&c).map_err(|_| CertError::RouteMismatch)?;
    assert_eq!(bounds::decode(&wire)?, c);
    assert!(bounds::decode(&wire.replacen('{', "{\"minima\":[],", 1)).is_err());
    let mut other = c.request.clone();
    other.inputs[0] = program(vec![x()]);
    assert_eq!(
        bounds::verify(&other, &c, Limits::default()),
        Err(CertError::ClaimMismatch)
    );
    let mut refuse = |_, _| Err(CertError::BudgetExceeded("stop"));
    assert_eq!(
        bounds::verify_with(&c.request, &c, Limits::default(), &mut refuse),
        Err(CertError::BudgetExceeded("stop"))
    );
    c.witness = witness(&["1"], &[]);
    assert_eq!(accept(&c), Err(CertError::CompletenessUnproved));
    Ok(())
}

#[test]
fn the_whole_line_and_a_finite_limit_at_both_ends() -> Result {
    let mut c = proof_for(vec![n("7")], &["1"], &[]);
    c.claim = Nonempty {
        infimum: at("7"),
        supremum: at("7"),
    };
    let r = accept(&c)?;
    assert_eq!(r.minima, [0]);
    assert_eq!(r.maxima, [0]);
    // 1/(1+x²). The cover includes the non-real denominator factor.
    c = proof_for(
        vec![
            x(),
            n("1"),
            apply(Op::Multiply, &[0, 0]),
            apply(Op::Add, &[1, 2]),
            apply(Op::Divide, &[1, 3]),
        ],
        &["0", "1", "0", "1"],
        &["0"],
    );
    c.claim = Nonempty {
        infimum: at("0"),
        supremum: at("1"),
    };
    let r = accept(&c)?;
    assert_eq!(r.maxima, [1]);
    assert!(r.minima.is_empty());
    Ok(())
}

#[test]
fn a_root_box_can_have_the_opposite_orientation() -> Result {
    // At x=0 and x=2 the image is in (-1,3), where y(y-4)
    // has a single root and its sign is reversed.
    let mut c = proof_for(vec![x()], &["0", "-2", "1"], &["0", "2"]);
    c.request.assumptions.push(program(vec![
        x(),
        n("2"),
        apply(Op::Subtract, &[0, 1]),
        apply(Op::Multiply, &[0, 2]),
        n("0"),
        apply(Op::LessEqual, &[3, 4]),
    ]));
    c.claim = Nonempty {
        infimum: Finite {
            value: bracket("-1", "3", &["0", "-4", "1"]),
        },
        supremum: at("2"),
    };
    assert_eq!(accept(&c)?.minima, [1]);
    c.claim = Nonempty {
        infimum: Finite {
            value: bracket("-1", "5", &["0", "-4", "1"]),
        },
        supremum: at("2"),
    };
    assert!(accept(&c).is_err());
    Ok(())
}
