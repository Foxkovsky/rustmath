use super::*;
use Order::{Negative as N, Positive as P, Unavailable as U, Zero as Z};

fn inspect(q: &Request, w: &Witness) -> Result<analysis::Report> {
    analysis::replay_with(q, w, Limits::default(), &mut |_, _| Ok(()))
}

fn one(terms: Vec<Term>) -> Request {
    query(Goal::Sign, vec![program(terms)])
}

fn triples(r: &analysis::Report) -> Vec<(Order, Order, Order)> {
    r.cells
        .iter()
        .map(|c| (c.sign, c.derivative, c.denominator))
        .collect()
}

#[test]
fn the_reduced_denominator_decides_poles_but_never_restores_a_hole() -> Result {
    let w = witness(&["0", "1"], &["0"]);
    let pole = one(vec![
        x(),
        n("2"),
        apply(Op::Power, &[0, 1]),
        apply(Op::Divide, &[0, 2]),
    ]);
    let r = inspect(&pole, &w)?;
    assert_eq!(triples(&r), [(N, N, N), (U, U, Z), (P, N, P)]);
    let hole = one(vec![
        n("1"),
        x(),
        apply(Op::Divide, &[0, 1]),
        apply(Op::Divide, &[0, 2]),
    ]);
    let r = inspect(&hole, &w)?;
    assert_eq!(triples(&r), [(N, P, P), (U, U, P), (P, P, P)]);
    let ext = r.extension.ok_or(CertError::ConclusionMismatch)?;
    assert_eq!(ext.numerator, ["0", "1"]);
    assert_eq!(ext.denominator, ["1"]);
    assert_eq!(ext.polynomial_part, ext.numerator);
    let zero = one(vec![n("0"), x(), apply(Op::Divide, &[0, 1])]);
    let r = inspect(&zero, &w)?;
    assert_eq!(triples(&r), [(Z, Z, P), (U, U, P), (Z, Z, P)]);
    Ok(())
}

#[test]
fn a_point_excluded_by_a_premise_can_still_be_an_intrinsic_critical_point() -> Result {
    let mut q = one(vec![x(), n("2"), apply(Op::Power, &[0, 1])]);
    q.assumptions
        .push(program(vec![x(), n("0"), apply(Op::Greater, &[0, 1])]));
    let r = inspect(&q, &witness(&["0", "1"], &["0"]))?;
    assert_eq!(triples(&r), [(P, N, P), (Z, Z, P), (P, P, P)]);
    assert!(r.cells[1].defined());
    assert!(!r.cells[1].in_domain());
    assert!(r.cells[2].in_domain());
    Ok(())
}

#[test]
fn an_empty_intrinsic_domain_has_no_extension() -> Result {
    let q = one(vec![
        n("0"),
        x(),
        apply(Op::Subtract, &[1, 1]),
        apply(Op::Divide, &[0, 2]),
    ]);
    let r = inspect(&q, &witness(&["1"], &[]))?;
    assert!(r.extension.is_none());
    assert_eq!(triples(&r), [(U, U, U)]);
    let mut h = one(vec![n("1")]);
    h.assumptions
        .push(program(vec![n("0"), apply(Op::Less, &[0, 0])]));
    let r = inspect(&h, &witness(&["1"], &[]))?;
    assert!(r.extension.is_some());
    assert!(!r.cells[0].in_domain());
    assert_eq!(triples(&r), [(P, Z, P)]);
    Ok(())
}

#[test]
fn the_cover_must_include_the_derivative_even_if_the_source_has_no_zero() -> Result {
    let q = one(vec![
        x(),
        n("1"),
        apply(Op::Divide, &[1, 0]),
        apply(Op::Add, &[0, 2]),
    ]);
    let short = witness(&["0", "1", "0", "1"], &["0"]);
    assert_eq!(inspect(&q, &short), Err(CertError::CompletenessUnproved));
    let w = witness(&["0", "-1", "0", "0", "0", "1"], &["-1", "0", "1"]);
    let r = inspect(&q, &w)?;
    assert_eq!(
        r.cells.iter().map(|c| c.derivative).collect::<Vec<_>>(),
        [P, Z, N, U, N, Z, P]
    );
    let mut c = analysis::Certificate {
        version: VERSION,
        request: q.clone(),
        witness: w,
        report: r,
    };
    let verify = |claim: &analysis::Certificate| analysis::verify(&q, claim, Limits::default());
    verify(&c)?;
    let wire = serde_json::to_string(&c).map_err(|_| CertError::RouteMismatch)?;
    assert_eq!(analysis::decode(&wire)?, c);
    assert!(
        analysis::decode(&wire.replace("\"version\":2", "\"version\":2,\"unknown\":0")).is_err()
    );
    c.report.cells[1].derivative = P;
    assert_eq!(verify(&c), Err(CertError::ConclusionMismatch));
    c.report.cells[1].derivative = Z;
    let f = c
        .report
        .extension
        .as_mut()
        .ok_or(CertError::RouteMismatch)?;
    assert_eq!(f.polynomial_part, ["0", "1"]);
    f.polynomial_part.push("1".into());
    assert_eq!(verify(&c), Err(CertError::ConclusionMismatch));
    Ok(())
}

#[test]
fn even_an_intermediate_principal_root_needs_a_different_analysis() {
    let q = one(vec![
        x(),
        apply(Op::Sqrt, &[0]),
        n("2"),
        apply(Op::Power, &[1, 2]),
    ]);
    assert_eq!(
        inspect(&q, &witness(&["0", "1"], &["0"])),
        Err(CertError::UnsupportedOperator)
    );
}
