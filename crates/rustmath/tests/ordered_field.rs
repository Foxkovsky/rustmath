use rustmath::{Goal, LeanExport, LeanProposition, Query, Session, Status};
use std::io::Write;
use std::process::{Command, Output, Stdio};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

fn export(q: Query<'_>, assumptions: &[&str]) -> Result<LeanExport> {
    let mut s = Session::default();
    let b = &mut s.budget();
    for a in assumptions {
        s = s.assuming(a, b)?;
    }
    let checked = s.run(q, b)?;
    let proof = checked.export_lean(b)?;
    let replay = s.verify_certificate(q, &checked.export(b)?, b)?;
    assert_eq!(proof, replay.export_lean(b)?);
    assert_eq!(proof.scope, "linearly_ordered_field");
    assert_eq!(
        proof.proposition == LeanProposition::Counterexample,
        checked.conclusion().status == Status::Disproved
    );
    for marker in ["sorry", "admit", "native_decide", "unsafe", "axiom "] {
        assert!(!proof.source.contains(marker));
    }
    Ok(proof)
}

fn lean(bin: &std::ffi::OsStr, source: &str) -> Result<Output> {
    let mut child = Command::new(bin)
        .args(["--stdin", "-j2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("missing proof input")?
        .write_all(source.as_bytes())?;
    Ok(child.wait_with_output()?)
}

#[test]
fn export_cannot_interpolate_names_or_turn_a_refutation_into_an_identity() -> Result {
    let report = export(Query::solve(r"2\mathit{sorry}+1=0"), &[])?;
    assert_eq!(report.proposition, LeanProposition::SolutionSet);
    assert!(report.source.contains("((-1 : R) / 2)"));
    let rejected = export(Query::compare(Goal::Solutions, "x^2=x", "x=1"), &[])?;
    assert_eq!(rejected.proposition, LeanProposition::Counterexample);
    assert!(rejected.source.contains("∃ x : R, ¬"));
    let s = Session::default();
    let b = &mut s.budget();
    for query in [
        Query::solve(r"\sqrt{x}=1"),
        Query::solve("x^2=2"),
        Query::derivative("x^2", "2x"),
    ] {
        assert!(matches!(
            s.run(query, b)?.export_lean(b),
            Err(rustmath::Error::Unsupported(_))
        ));
    }
    Ok(())
}

#[test]
fn check_concrete_ordered_field_proofs_in_lean() -> Result {
    use Goal::{Common, Implies, Solutions, Strict};
    let questions: &[(Query<'_>, &[&str])] = &[
        (Query::solve("2x+1=0"), &[]),
        (Query::solve("x^2-5x+6=0"), &[]),
        (Query::solve(r"x^2-5x+6\le 0"), &[]),
        (Query::solve(r"\frac{x+2}{x-1}>0"), &[]),
        (Query::solve(r"\frac{x^2-1}{x-1}=x+1"), &[]),
        (Query::solve("0.5x=1"), &["x>0"]),
        (Query::solve(r"x=0\lor 1/x>0"), &[]),
        (Query::solve(r"x\ne0\land 1/x<0"), &[]),
        (Query::solve(r"\operatorname{require}(x=1,1/x)"), &[]),
        (Query::sign("1/x"), &[]),
        (Query::sign("x^2-5x+6"), &[]),
        (Query::compare(Strict, "x/x", "1"), &["x>0"]),
        (Query::compare(Common, "x/x", "1"), &[]),
        (Query::compare(Strict, "x/x", "1"), &[]),
        (Query::compare(Solutions, "x^2=x", "x=1"), &[]),
        (Query::compare(Implies, "x=1", "x^2=x"), &[]),
        (Query::compare(Strict, r"x=0\lor x=1", "x^2=x"), &[]),
        (Query::compare(Strict, r"x\ne 0\land 1/x=1", "x=1"), &[]),
        (Query::compare(Solutions, "x/x=1", r"x\ne 0"), &[]),
        (Query::solve("1/0=0"), &[]),
        (Query::solve("1=1"), &[]),
        (Query::solve(r"\neg(x=0)"), &[]),
        (Query::solve(r"x^{-1}=2"), &[]),
        (Query::solve(r"x^{0}=1"), &[]),
        (Query::solve(r"3x+1>0"), &[]),
        (Query::solve(r"(x-2)(x+1)=0"), &[]),
        (Query::solve(r"x=1\implies x/x=1"), &[]),
        (Query::solve(r"x=0\Leftrightarrow 1/x=2"), &[]),
        (Query::solve(r"x^2\ge 0"), &[]),
        (Query::solve(r"x^2<0"), &[]),
        (Query::solve(r"(x^2-1)/(x-1)=x+1"), &["x>1"]),
        (Query::sign("x^2"), &[]),
        (Query::compare(Strict, "2(x+1)", "2x+2"), &[]),
        (Query::compare(Common, "x^2/x", "x"), &[]),
        (Query::compare(Strict, "x^2=1", "x=1"), &[]),
    ];
    let mut all = String::from("import Std\n");
    for (i, (query, assumptions)) in questions.iter().enumerate() {
        let artifact = export(*query, assumptions).map_err(|e| format!("case {i}: {e}"))?;
        let text = artifact
            .source
            .strip_prefix("import Std\n")
            .ok_or("missing import")?;
        all.push_str(&format!("\nnamespace Case{i}\n{text}end Case{i}\n"));
    }
    let Some(bin) = std::env::var_os("RUSTMATH_LEAN_BIN") else {
        return Ok(());
    };
    let result = lean(&bin, &all)?;
    let log = String::from_utf8(result.stdout)?;
    assert!(
        result.status.success(),
        "{} {log}",
        String::from_utf8_lossy(&result.stderr)
    );
    check_axioms(&log, questions.len())
}

fn check_axioms(log: &str, expected: usize) -> Result {
    let mut reports = 0;
    for line in log.lines() {
        if line.contains("does not depend on any axioms") {
            reports += 1;
        } else if let Some((_, list)) = line.split_once("depends on axioms: ") {
            let names = list
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or("missing axioms")?;
            for name in names.split(',') {
                assert!(
                    matches!(name.trim(), "propext" | "Classical.choice" | "Quot.sound"),
                    "{line}"
                );
            }
            reports += 1;
        }
    }
    assert_eq!(reports, expected, "{log}");
    Ok(())
}

#[test]
fn altered_answers_guards_and_counterexamples_are_rejected_by_lean() -> Result {
    for (q, before, wrong) in [
        (Query::solve("2x+1=0"), "((-1 : R) / 2)", "((1 : R) / 2)"),
        (Query::solve("x>0"), "((0 : R) < x)", "((0 : R) ≤ x)"),
        (Query::solve("x/x=1"), "(x ≠ 0)", "True"),
        (
            Query::compare(Goal::Solutions, "x^2=x", "x=1"),
            "⟨(0 : R)",
            "⟨(1 : R)",
        ),
    ] {
        let artifact = export(q, &[])?;
        let altered = artifact.source.replace(before, wrong);
        assert_ne!(artifact.source, altered, "{q:?}");
        if let Some(bin) = std::env::var_os("RUSTMATH_LEAN_BIN") {
            let output = lean(&bin, &altered)?;
            assert!(!output.status.success(), "{q:?}");
            assert!(String::from_utf8(output.stdout)?.contains("`grind` failed"));
        }
    }
    Ok(())
}
