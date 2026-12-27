//! Differential Rust-vs-Lean4 checker agreement harness for algebraic, calculus,
//! trigonometric, and sound-only step certificates (`EqStepQ`, `IneqStepQ`, `FtcBarQ`,
//! `TrigCircleQ`, `ImplicationStepQ`, `SubstCheckQ`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertError, CertExpr, CertRat, CertRelOp, CertificateEnvelope,
    Claim, Completeness, Conclusion, EqStepOpSpec, ImplicationOpSpec, IneqStepOpSpec, TrigCircleOp,
    Verdict, Witness, export_certificate_lean, verify_certificate,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn env_comp(
    problem: CertExpr,
    completeness: Completeness,
    conclusion: Conclusion,
    witness: Witness,
) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets: Vec::new(),
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness,
        },
        witness,
    }
}

fn run_lean_snippet(name: &str, source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_steps_eq_{name}.lean"));
    std::fs::write(&tmp, source).unwrap();
    let out = std::process::Command::new(&bin)
        .env("LEAN_PATH", &path)
        .arg(&tmp)
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "Lean 4 rejected `{name}`:\n{source}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn assert_rust_and_lean_accept(name: &str, cert: &CertificateEnvelope) {
    let budget = Budget::default();
    assert_eq!(
        verify_certificate(cert, &cert.claim, &budget),
        Ok(Verdict::Accepted),
        "Rust checker unexpectedly rejected `{name}`"
    );
    let lean = export_certificate_lean(cert, name, &budget).unwrap();
    run_lean_snippet(name, &lean);
}

#[test]
fn eq_step_agrees_on_valid_and_zero_scale_mutation() {
    let budget = Budget::default();
    let eq_ok = env_comp(
        CertExpr::PolyEqStep {
            lhs: vec![r(-2, 1), r(1, 1)],
            rhs: vec![r(3, 1)],
        },
        Completeness::Complete,
        Conclusion::EqStepResult {
            lhs_after: vec![r(0, 1), r(1, 1)],
            rhs_after: vec![r(5, 1)],
        },
        Witness::EqStepQ {
            op_spec: EqStepOpSpec::AddPoly {
                delta: vec![r(2, 1)],
            },
        },
    );
    assert_rust_and_lean_accept("eq_step_add_ok", &eq_ok);
    let eq_zero_scale = env_comp(
        CertExpr::PolyEqStep {
            lhs: vec![r(-2, 1), r(1, 1)],
            rhs: vec![r(3, 1)],
        },
        Completeness::Complete,
        Conclusion::EqStepResult {
            lhs_after: Vec::new(),
            rhs_after: Vec::new(),
        },
        Witness::EqStepQ {
            op_spec: EqStepOpSpec::ScaleConst { factor: r(0, 1) },
        },
    );
    assert!(verify_certificate(&eq_zero_scale, &eq_zero_scale.claim, &budget).is_err());
    let lean_reject = "\
import EqEquivCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_eq_zero_scale :
    checkEqStep (.scaleConst (i 0)) [i (-2), i 1] [i 3] [] [] = false := by decide
";
    run_lean_snippet("reject_eq_zero_scale", lean_reject);
}

#[test]
fn ineq_step_agrees_on_valid_and_unflipped_mutation() {
    let budget = Budget::default();
    let ineq_ok = env_comp(
        CertExpr::PolyIneqStep {
            rel: CertRelOp::Lt,
            lhs: vec![r(0, 1), r(-2, 1)],
            rhs: vec![r(4, 1)],
        },
        Completeness::Complete,
        Conclusion::IneqStepResult {
            rel_after: CertRelOp::Gt,
            lhs_after: vec![r(0, 1), r(1, 1)],
            rhs_after: vec![r(-2, 1)],
        },
        Witness::IneqStepQ {
            op_spec: IneqStepOpSpec::ScaleConst { factor: r(-1, 2) },
        },
    );
    assert_rust_and_lean_accept("ineq_step_flip_ok", &ineq_ok);
    let mut ineq_unflipped = ineq_ok;
    ineq_unflipped.claim.conclusion = Conclusion::IneqStepResult {
        rel_after: CertRelOp::Lt,
        lhs_after: vec![r(0, 1), r(1, 1)],
        rhs_after: vec![r(-2, 1)],
    };
    assert!(verify_certificate(&ineq_unflipped, &ineq_unflipped.claim, &budget).is_err());
    let lean_reject = "\
import IneqStepCert
open RustMath.Cert
private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_ineq_unflipped :
    checkIneqStep (.scaleConst (r (-1) 2)) .lt [i 0, i (-2)] [i 4] .lt [i 0, i 1] [i (-2)] = false := by
  decide
";
    run_lean_snippet("reject_ineq_unflipped", lean_reject);
}

#[test]
fn ftc_bar_and_trig_circle_agree_on_valid_and_mutated_claims() {
    let budget = Budget::default();
    let ftc_ok = env_comp(
        CertExpr::PolyArea {
            poly: vec![r(1, 1), r(-2, 1), r(3, 1)],
            lower: r(0, 1),
            upper: r(2, 1),
        },
        Completeness::Complete,
        Conclusion::FtcBarResult {
            fa: r(0, 1),
            fb: r(6, 1),
            total: r(6, 1),
        },
        Witness::FtcBarQ {
            antideriv: vec![r(0, 1), r(1, 1), r(-1, 1), r(1, 1)],
        },
    );
    assert_rust_and_lean_accept("ftc_bar_eq_ok", &ftc_ok);
    let mut ftc_bad = ftc_ok;
    ftc_bad.claim.conclusion = Conclusion::FtcBarResult {
        fa: r(0, 1),
        fb: r(6, 1),
        total: r(7, 1),
    };
    assert!(verify_certificate(&ftc_bad, &ftc_bad.claim, &budget).is_err());

    let trig_ok = env_comp(
        CertExpr::TrigCircle {
            op_kind: TrigCircleOp::DoubleAngle,
            first: (r(3, 5), r(4, 5)),
            second: None,
        },
        Completeness::Complete,
        Conclusion::TrigCirclePair {
            cos_val: r(-7, 25),
            sin_val: r(24, 25),
        },
        Witness::TrigCircleQ {
            cos_val: r(-7, 25),
            sin_val: r(24, 25),
        },
    );
    assert_rust_and_lean_accept("trig_double_eq_ok", &trig_ok);
    let mut trig_bad = trig_ok;
    trig_bad.claim.conclusion = Conclusion::TrigCirclePair {
        cos_val: r(7, 25),
        sin_val: r(24, 25),
    };
    assert!(verify_certificate(&trig_bad, &trig_bad.claim, &budget).is_err());

    let lean_rejects = "\
import FtcBarCert
import TrigCircleCert
open RustMath.Cert
private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_ftc_trig_mutations :
    checkFtcBar [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] (i 0) (i 2) (i 0) (i 6) (i 7) = false ∧
    checkTrigDouble (r 3 5) (r 4 5) (r 7 25) (r 24 25) = false := by
  decide
";
    run_lean_snippet("reject_ftc_trig", lean_rejects);
}

#[test]
fn implication_and_subst_enforce_sound_only_and_agree_with_lean() {
    let budget = Budget::default();
    let imp_sound = env_comp(
        CertExpr::PolyEqStep {
            lhs: vec![r(1, 1), r(1, 1)],
            rhs: vec![r(3, 1)],
        },
        Completeness::SoundOnly,
        Conclusion::ImplicationResult {
            lhs_after: vec![r(1, 1), r(2, 1), r(1, 1)],
            rhs_after: vec![r(9, 1)],
        },
        Witness::ImplicationStepQ {
            op_spec: ImplicationOpSpec::SquareBothSides,
        },
    );
    assert_rust_and_lean_accept("imp_square_sound_ok", &imp_sound);
    let mut imp_complete = imp_sound;
    imp_complete.claim.completeness = Completeness::Complete;
    assert_eq!(
        verify_certificate(&imp_complete, &imp_complete.claim, &budget),
        Err(CertError::CompletenessUnproved)
    );

    let subst_sound = env_comp(
        CertExpr::PolyEqStep {
            lhs: vec![r(-1, 1), r(0, 1), r(1, 1)],
            rhs: Vec::new(),
        },
        Completeness::SoundOnly,
        Conclusion::SubstRootsVerified {
            roots: vec![r(-1, 1), r(1, 1)],
        },
        Witness::SubstCheckQ {
            roots: vec![r(-1, 1), r(1, 1)],
        },
    );
    assert_rust_and_lean_accept("subst_quad_sound_ok", &subst_sound);
    let mut subst_complete = subst_sound;
    subst_complete.claim.completeness = Completeness::Complete;
    assert_eq!(
        verify_certificate(&subst_complete, &subst_complete.claim, &budget),
        Err(CertError::CompletenessUnproved)
    );
}
