use rustmath::{
    Budget, Error, Interpretation, Limits, LinearSpace, Profile, Rational, Resource, Result,
    Session, Status, Timing,
};
use serde_json::json;

const CASES: &str = r"\begin{cases}2x+y=5\\x-y=1\end{cases}";
const MATRIX: &str = r"\begin{pmatrix}2&1&5\\1&-1&1\end{pmatrix}";
const VARS: &[&str] = &["x", "y"];

#[test]
fn the_equations_and_augmented_matrix_have_the_same_point_but_different_claims() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let point = s.solve_linear(CASES, VARS, b)?;
    let matrix = s.solve_linear(MATRIX, VARS, b)?;
    assert_eq!(point.conclusion(), matrix.conclusion());
    assert_eq!(point.conclusion().status, Status::Certified);
    assert!(point.conclusion().complete);
    assert_eq!(point.conclusion().domain, r"\mathbb{R}^{2}");
    assert_eq!(
        point.conclusion().solutions,
        r"\begin{cases}x=2\\y=1\end{cases}"
    );
    assert_eq!(
        point.point_at(&[], b)?,
        Some(vec![Rational::from(2), Rational::one()])
    );
    assert!(point.point_at(&[Rational::one()], b).is_err());
    let json = point.export(b)?;
    assert_eq!(s.verify_linear_certificate(CASES, VARS, &json, b)?, point);
    for other in [MATRIX, r"\begin{cases}2x+y=5\\x-y=0\end{cases}"] {
        assert!(s.verify_linear_certificate(other, VARS, &json, b).is_err());
    }
    assert!(
        s.verify_linear_certificate(CASES, &["y", "x"], &json, b)
            .is_err()
    );
    assert!(
        s.verify_linear_certificate(MATRIX, &["z", "y"], &matrix.export(b)?, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn original_free_names_are_the_actual_parameters_including_indexed_names() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let names = ["t", r"t_{1}", r"\tau"];
    let result = s.solve_linear(r"2t+3t_1-2\tau=-1", &names, b)?;
    let answer = result.conclusion();
    assert_eq!(
        answer.space,
        LinearSpace::Affine {
            origin: vec![r"-\frac{1}{2}".into(), "0".into(), "0".into()],
            free_indices: vec![1, 2],
            directions: vec![
                vec![r"-\frac{3}{2}".into(), "1".into(), "0".into()],
                vec!["1".into(), "0".into(), "1".into()]
            ],
        }
    );
    let _ = s.parse(&answer.solutions, b)?;
    assert_eq!(
        result.point_at(&[2.into(), 4.into()], b)?,
        Some(vec![Rational::ratio(1, 2)?, 2.into(), 4.into()])
    );
    let canonical = &result.statement().left;
    assert_eq!(
        s.verify_linear_certificate(canonical, &names, &result.export(b)?, b)?,
        result
    );
    Ok(())
}

#[test]
fn zero_rows_empty_systems_and_rejected_inputs_cannot_be_confused() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let plane = s.solve_linear("0=0", VARS, b)?;
    assert_eq!(
        plane.point_at(&[3.into(), 7.into()], b)?,
        Some(vec![3.into(), 7.into()])
    );
    let empty = s.solve_linear(r"\begin{cases}x=y\\2x-2y=1\end{cases}", VARS, b)?;
    assert_eq!(empty.conclusion().space, LinearSpace::Empty);
    assert_eq!(empty.point_at(&[], b)?, None);
    assert_eq!(empty.conclusion().solutions, r"\varnothing");
    assert_eq!(
        s.verify_linear_certificate(&empty.statement().left, VARS, &empty.export(b)?, b)?,
        empty
    );
    for bad in [
        "x+y",
        "x=y^2",
        "x/y=1",
        "0(1/x)=0",
        "0=1/0",
        "z=0",
        "x>0",
        r"\begin{pmatrix}1&2\end{pmatrix}",
    ] {
        assert!(s.solve_linear(bad, VARS, b).is_err(), "{bad}");
    }
    for bad in [
        &[][..],
        &["x", "x"],
        &["x_1", "x_{1}"],
        &["x", "1"],
        &["z+1"],
    ] {
        assert!(s.solve_linear("0=0", bad, b).is_err());
    }
    assert!(s.assuming("x>0", b)?.solve_linear(CASES, VARS, b).is_err());
    assert!(
        s.for_variable("x", b)?
            .solve_linear(CASES, VARS, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn definitions_expand_once_and_replay_binds_the_expanded_program() -> Result<()> {
    let s = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut s.budget();
    let f = s.define("f(z)", "3", Timing::Captured, b)?;
    let a = f.solve_linear("f(x)=x", &["x"], b)?;
    assert_eq!(a.point_at(&[], b)?, Some(vec![3.into()]));
    let wire = a.export(b)?;
    assert_eq!(
        s.verify_linear_certificate(&a.statement().left, &["x"], &wire, b)?,
        a
    );
    assert!(
        f.verify_linear_certificate("f(x)=x", &["x"], &wire, b)
            .is_err()
    );
    assert!(f.solve_linear("f(1/x)=x+3", &["x"], b).is_err());
    assert!(f.solve_linear("x=1", &["f", "x"], b).is_err());
    Ok(())
}

#[test]
fn changing_an_entry_or_a_budget_never_yields_partial_success() -> Result<()> {
    let s = Session::default();
    let b = &mut s.budget();
    let a = s.solve_linear(CASES, VARS, b)?;
    let mut bad = json!(a.certificate());
    bad["witness"]["lu"][1][1] = json!("-1");
    assert!(
        s.verify_linear_certificate(CASES, VARS, &bad.to_string(), b)
            .is_err()
    );
    let limited = |input_bytes| {
        Budget::new(Limits {
            input_bytes,
            ..Limits::BATCH
        })
    };
    assert_eq!(
        s.solve_linear(CASES, VARS, &mut limited(CASES.len())),
        Err(Error::Resource(Resource::Input))
    );
    let proof = a.export(b)?;
    let bytes = CASES.len() + proof.len() + 2;
    assert!(
        s.verify_linear_certificate(CASES, VARS, &proof, &mut limited(bytes))
            .is_ok()
    );
    assert!(
        s.verify_linear_certificate(CASES, VARS, &proof, &mut limited(bytes - 1))
            .is_err()
    );
    Ok(())
}
