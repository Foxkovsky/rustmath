//! Opt-in release measurements. There is intentionally no time assertion.
//! Every recorded result must round-trip and match an exact expected answer.

use rustmath::{Query, Result, Session, Status};
use std::{
    hint::black_box,
    time::{Duration, Instant},
};

fn report(label: &str, mut samples: Vec<Duration>) {
    samples.sort_unstable();
    let n = samples.len();
    eprintln!(
        "{label} n={n} median={:?} p95={:?} max={:?}",
        samples[(n - 1) / 2],
        samples[(95 * n - 1) / 100],
        samples[n - 1]
    );
}

fn measure(name: &str, source: &str, expected: &str, n: usize) -> Result<()> {
    let session = Session::default();
    let q = Query::solve(source);
    let checked = session.run(q, &mut session.budget())?;
    assert_eq!(checked.conclusion().status, Status::Certified);
    assert_eq!(checked.conclusion().solutions.as_deref(), Some(expected));
    let proof = checked.export(&mut session.budget())?;
    let mut solve = Vec::with_capacity(n);
    let mut encode = Vec::with_capacity(n);
    let mut verify = Vec::with_capacity(n);
    for i in 0..n + 8 {
        let start = Instant::now();
        let result = black_box(session.run(black_box(q), &mut session.budget())?);
        let t = start.elapsed();
        assert_eq!(result, checked);
        let start = Instant::now();
        let wire = black_box(result.export(&mut session.budget())?);
        let e = start.elapsed();
        assert_eq!(wire, proof);
        let start = Instant::now();
        let replay =
            black_box(session.verify_certificate(q, black_box(&wire), &mut session.budget())?);
        let v = start.elapsed();
        assert_eq!(replay, checked);
        if i >= 8 {
            solve.push(t);
            encode.push(e);
            verify.push(v);
        }
    }
    eprintln!("{name} proof bytes={}", proof.len());
    report("solve", solve);
    report("encode", encode);
    report("replay", verify);
    Ok(())
}

#[test]
#[ignore = "measure in release mode without competing jobs"]
fn checked_latency() -> Result<()> {
    measure("quadratic", "x^2-5x+6=0", r"\{2,3\}", 1000)?;
    measure(
        "hole",
        r"\frac{x^2-1}{x-1}=x+1",
        r"(-\infty,1) \cup (1,\infty)",
        1000,
    )?;
    measure("root", r"\sqrt{x+2}=x", r"\{2\}", 1000)?;
    measure("shared", "(x^2+2x+1)^8=(x^2+2x+1)^8", r"\mathbb{R}", 100)?;
    measure(
        "seven",
        "(x-1)(x+2)(x-3)(x+4)(x-5)(x+6)(x-7)=0",
        r"\{-6,-4,-2,1,3,5,7\}",
        100,
    )
}
