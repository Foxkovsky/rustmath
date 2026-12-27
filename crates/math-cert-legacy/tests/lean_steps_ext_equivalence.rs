//! Differential Rust-vs-Lean4 checker agreement across the remaining 10 compositional step
//! routes: `DomainFilterQ`, `DerivStepQ`, `IntegralIbpQ`, `IntegralUSubstQ`, `PolyOutcomeQ`,
//! `InjectiveStepQ`, `LinearSysStepQ`, `OdeStepQ`, `TrigCosEqQ`/`TrigCosGeQ`, and `LimitStepQ`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, DerivStepKind, InjectiveMapSpec, PolyOutcomeKind, RatLimitTarget, RowOpSpec,
    Verdict, Witness, export_certificate_lean, verify_certificate,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn env(problem: CertExpr, conclusion: Conclusion, witness: Witness) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets: Vec::new(),
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness: Completeness::Complete,
        },
        witness,
    }
}

fn run_lean(name: &str, source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_stepext_eq_{name}.lean"));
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

fn check_accept(name: &str, cert: &CertificateEnvelope) {
    let budget = Budget::default();
    assert_eq!(
        verify_certificate(cert, &cert.claim, &budget),
        Ok(Verdict::Accepted),
        "Rust checker unexpectedly rejected `{name}`"
    );
    let lean = export_certificate_lean(cert, name, &budget).unwrap();
    run_lean(name, &lean);
}

fn dom_filter_cert() -> CertificateEnvelope {
    env(
        CertExpr::DomainFilterProblem {
            guards: vec![vec![r(-2, 1), r(1, 1)]],
            candidates: vec![r(1, 1), r(2, 1), r(3, 1)],
        },
        Conclusion::DomainFilterResult {
            kept: vec![r(1, 1), r(3, 1)],
            discarded: vec![r(2, 1)],
        },
        Witness::DomainFilterQ {
            kept: vec![r(1, 1), r(3, 1)],
            discarded: vec![r(2, 1)],
        },
    )
}

#[test]
fn domain_filter_poly_outcome_and_injective_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let dom_ok = dom_filter_cert();
    check_accept("stepext_dom_ok", &dom_ok);
    let mut dom_bad = dom_ok;
    dom_bad.claim.conclusion = Conclusion::DomainFilterResult {
        kept: vec![r(1, 1), r(2, 1), r(3, 1)],
        discarded: Vec::new(),
    };
    assert!(verify_certificate(&dom_bad, &dom_bad.claim, &budget).is_err());

    let out_ok = env(
        CertExpr::PolyEqStep {
            lhs: vec![r(3, 1), r(1, 1)],
            rhs: vec![r(7, 1), r(1, 1)],
        },
        Conclusion::PolyOutcome {
            outcome: PolyOutcomeKind::NoSolution,
        },
        Witness::PolyOutcomeQ {
            kind: PolyOutcomeKind::NoSolution,
        },
    );
    check_accept("stepext_out_ok", &out_ok);

    let inj_ok = env(
        CertExpr::InjectiveEval {
            lhs: r(-3, 1),
            rhs: r(-3, 1),
        },
        Conclusion::InjectivePair {
            f_lhs: r(-27, 1),
            f_rhs: r(-27, 1),
        },
        Witness::InjectiveStepQ {
            map_spec: InjectiveMapSpec::Cube,
        },
    );
    check_accept("stepext_inj_ok", &inj_ok);

    let lean_rejects = "\
import DomainFilterCert
import PolyOutcomeCert
import InjectiveCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_doi_stepext :
    checkDomainFilter [[i (-2), i 1]] [i 1, i 2, i 3] [i 1, i 2, i 3] [] = false ∧
    checkPolyOutcome [i 3, i 1] [i 7, i 1] .identity = false ∧
    checkInjectiveStep (.affine (i 0) (i 3)) (i 4) (i 5) (i 3) (i 3) = false := by
  decide
";
    run_lean("reject_doi", lean_rejects);
}

#[test]
fn deriv_ibp_and_usubst_steps_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let deriv_ok = env(
        CertExpr::PolyPair {
            f: vec![r(0, 1), r(0, 1), r(1, 1)],
            g: vec![r(1, 1), r(2, 1)],
        },
        Conclusion::DerivStepResult {
            derivative: vec![r(4, 1), r(8, 1)],
        },
        Witness::DerivStepQ {
            kind: DerivStepKind::ChainRule,
        },
    );
    check_accept("stepext_chain_ok", &deriv_ok);

    let ibp_ok = env(
        CertExpr::PolyPair {
            f: vec![r(0, 1), r(1, 1)],
            g: vec![r(0, 1), r(2, 1)],
        },
        Conclusion::IbpStepResult {
            remainder: vec![r(0, 1), r(0, 1), r(1, 1)],
        },
        Witness::IntegralIbpQ {
            v: vec![r(0, 1), r(0, 1), r(1, 1)],
        },
    );
    check_accept("stepext_ibp_ok", &ibp_ok);

    let usub_ok = env(
        CertExpr::PolyFunction {
            poly: vec![r(6, 1), r(24, 1), r(24, 1)],
        },
        Conclusion::USubstResult {
            antideriv: vec![r(1, 1), r(6, 1), r(12, 1), r(8, 1)],
        },
        Witness::IntegralUSubstQ {
            outer_f: vec![r(0, 1), r(0, 1), r(0, 1), r(1, 1)],
            inner_g: vec![r(1, 1), r(2, 1)],
        },
    );
    check_accept("stepext_usub_ok", &usub_ok);
    let mut usub_bad = usub_ok;
    usub_bad.claim.problem = CertExpr::PolyFunction {
        poly: vec![r(3, 1), r(12, 1), r(12, 1)],
    };
    assert!(verify_certificate(&usub_bad, &usub_bad.claim, &budget).is_err());

    let lean_rejects = "\
import DerivStepCert
import IntegralStepCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_calc_stepext :
    checkDerivStep .chainRule [i 0, i 0, i 1] [i 1, i 2] [i 2, i 4] = false ∧
    checkIbpStep [i 0, i 1] [i 0, i 2] [i 0, i 0, i 1] [i 0, i 1] = false ∧
    checkUSubstStep [i 0, i 0, i 0, i 1] [i 1, i 2] [i 3, i 12, i 12] [i 1, i 6, i 12, i 8] = false := by
  decide
";
    run_lean("reject_calc", lean_rejects);
}

#[test]
fn linear_sys_and_ode_steps_agree_between_rust_and_lean() {
    let a_after = vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-2, 1)]];
    let b_after = vec![r(5, 1), r(-4, 1)];
    let sys_ok = env(
        CertExpr::LinearSysRowOp {
            a_before: vec![vec![r(1, 1), r(2, 1)], vec![r(3, 1), r(4, 1)]],
            b_before: vec![r(5, 1), r(11, 1)],
            op_spec: RowOpSpec::AddMul {
                src: 0,
                dst: 1,
                factor: r(-3, 1),
            },
        },
        Conclusion::LinearSysTransformed {
            a_after: a_after.clone(),
            b_after: b_after.clone(),
        },
        Witness::LinearSysStepQ { a_after, b_after },
    );
    check_accept("stepext_linsys_ok", &sys_ok);

    let ode_ok = env(
        CertExpr::PolyPair {
            f: Vec::new(),
            g: vec![r(0, 1), r(2, 1)],
        },
        Conclusion::OdeStepVerified,
        Witness::OdeStepQ {
            mu: vec![r(1, 1)],
            y: vec![r(0, 1), r(0, 1), r(1, 1)],
        },
    );
    check_accept("stepext_ode_ok", &ode_ok);

    let lean_rejects = "\
import SystemEquivCert
import OdeStepCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_so_stepext :
    checkLinearSysStep 2 2 (.addMul 0 1 (i (-3))) [[i 1, i 2], [i 3, i 4]] [i 5, i 11]
      [[i 1, i 2], [i 0, i (-2)]] [i 5, i (-3)] = false ∧
    checkOdeIntegratingFactor [] [i 0, i 2] [] [i 0, i 0, i 1] = false := by
  decide
";
    run_lean("reject_so", lean_rejects);
}

#[test]
fn trig_bounds_and_lhopital_steps_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let trig_eq_ok = env(
        CertExpr::TrigCosBound { target: r(5, 4) },
        Conclusion::TrigCosEqResult { point: None },
        Witness::TrigCosEqQ { point: None },
    );
    check_accept("stepext_trigeq_ok", &trig_eq_ok);

    let pt = Some((r(3, 5), r(4, 5)));
    let mut trig_ge_ok = env(
        CertExpr::TrigCosBound { target: r(1, 2) },
        Conclusion::TrigCosGeResult {
            always_holds: false,
            point: pt.clone(),
        },
        Witness::TrigCosGeQ { point: pt },
    );
    trig_ge_ok.claim.completeness = Completeness::SoundOnly;
    check_accept("stepext_trigge_ok", &trig_ge_ok);

    let lhop_ok = env(
        CertExpr::RationalLimit {
            num: vec![r(-4, 1), r(0, 1), r(1, 1)],
            den: vec![r(-2, 1), r(1, 1)],
            target: RatLimitTarget::Finite { x0: r(2, 1) },
        },
        Conclusion::LimitLhopitalValue { value: r(4, 1) },
        Witness::LimitStepQ {
            q: vec![r(2, 1), r(1, 1)],
            r: vec![r(1, 1)],
        },
    );
    check_accept("stepext_lhop_ok", &lhop_ok);
    let mut lhop_bad = lhop_ok;
    lhop_bad.claim.conclusion = Conclusion::LimitLhopitalValue { value: r(3, 1) };
    assert!(verify_certificate(&lhop_bad, &lhop_bad.claim, &budget).is_err());

    let lean_rejects = "\
import TrigEqBoundCert
import LimitStepCert
open RustMath.Cert
private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_tl_stepext :
    checkTrigCosEq (r 3 5) none = false ∧
    checkTrigCosGe (r 4 5) false (some (r 3 5, r 4 5)) = false ∧
    checkLimitLhopitalStep [i (-4), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 3) = false := by
  decide
";
    run_lean("reject_tl", lean_rejects);
}
