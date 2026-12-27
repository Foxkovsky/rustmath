//! Differential Rust-vs-Lean4 checker agreement harness across 8 Micro-TCB routes
//! (`GeoSeriesQ`, `FiniteSumQ`, `OdePolyQ`, `FuncExtremaQ`, `RatLimitQ`, `LaplacePolyQ`,
//! `CombinatoricsQ`, `NumberTheoryQ`) — checking both valid certificates and forged mutations
//! in `math-cert-legacy` and the live Lean 4.24.0 kernel (`by decide`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, CombOp,
    Completeness, Conclusion, FuncFeatureKind, RatLimitTarget, Verdict, Witness,
    export_certificate_lean, verify_certificate,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn env_base(
    problem: CertExpr,
    base_set: BaseSet,
    conclusion: Conclusion,
    witness: Witness,
) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets: Vec::new(),
            base_set,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion,
            completeness: Completeness::Complete,
        },
        witness,
    }
}

fn env(problem: CertExpr, conclusion: Conclusion, witness: Witness) -> CertificateEnvelope {
    env_base(problem, BaseSet::Reals, conclusion, witness)
}

fn run_lean_snippet(name: &str, source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_routes_eq_{name}.lean"));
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
        "Rust checker unexpectedly rejected valid `{name}`"
    );
    let lean = export_certificate_lean(cert, name, &budget).unwrap();
    run_lean_snippet(name, &lean);
}

#[test]
fn geo_series_and_finite_sum_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let geo_ok = env(
        CertExpr::GeoSeries {
            first_term: r(3, 1),
            ratio: r(-1, 3),
        },
        Conclusion::GeoSeriesSum { sum: r(9, 4) },
        Witness::GeoSeriesQ {
            first_term: r(3, 1),
            ratio: r(-1, 3),
        },
    );
    assert_rust_and_lean_accept("eq_geo_ok", &geo_ok);
    let mut geo_bad = geo_ok;
    geo_bad.claim.conclusion = Conclusion::GeoSeriesSum { sum: r(2, 1) };
    assert!(verify_certificate(&geo_bad, &geo_bad.claim, &budget).is_err());

    let sum_ok = env(
        CertExpr::FinitePolySum {
            term_poly: vec![r(0, 1), r(0, 1), r(1, 1)],
            start: 0,
            count: 10,
        },
        Conclusion::FiniteSumValue { total: r(285, 1) },
        Witness::FiniteSumQ {
            telescoping_poly: vec![r(0, 1), r(1, 6), r(-1, 2), r(1, 3)],
        },
    );
    assert_rust_and_lean_accept("eq_sum_ok", &sum_ok);
    let mut sum_bad = sum_ok;
    sum_bad.claim.conclusion = Conclusion::FiniteSumValue { total: r(286, 1) };
    assert!(verify_certificate(&sum_bad, &sum_bad.claim, &budget).is_err());

    let lean_rejects = "\
import GeoSeriesCert
import FiniteSumCert
open RustMath.Cert
private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_geo_sum_mutations :
    checkGeoSeries (i 3) (r (-1) 3) (i 2) = false ∧
    checkFiniteSum [i 0, i 0, i 1] [i 0, r 1 6, r (-1) 2, r 1 3] 0 10 (i 286) = false := by
  decide
";
    run_lean_snippet("reject_geo_sum", lean_rejects);
}

#[test]
fn ode_poly_and_rat_limit_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let ode_ok = env(
        CertExpr::OdeLinearConst {
            a2: r(0, 1),
            a1: r(1, 1),
            a0: r(1, 1),
            forcing: vec![r(0, 1), r(1, 1)],
            ic: Some((r(1, 1), r(0, 1))),
        },
        Conclusion::OdePolySolution {
            solution_coeffs: vec![r(-1, 1), r(1, 1)],
        },
        Witness::OdePolyQ {
            solution_coeffs: vec![r(-1, 1), r(1, 1)],
        },
    );
    assert_rust_and_lean_accept("eq_ode_ok", &ode_ok);
    let mut ode_bad = ode_ok;
    ode_bad.claim.problem = CertExpr::OdeLinearConst {
        a2: r(0, 1),
        a1: r(1, 1),
        a0: r(1, 1),
        forcing: vec![r(0, 1), r(1, 1)],
        ic: Some((r(1, 1), r(1, 1))),
    };
    assert!(verify_certificate(&ode_bad, &ode_bad.claim, &budget).is_err());

    let lim_ok = env(
        CertExpr::RationalLimit {
            num: vec![r(-4, 1), r(0, 1), r(1, 1)],
            den: vec![r(-2, 1), r(1, 1)],
            target: RatLimitTarget::Finite { x0: r(2, 1) },
        },
        Conclusion::RatLimitValue { value: r(4, 1) },
        Witness::RatLimitQ {
            multiplicity: 1,
            reduced_num: vec![r(2, 1), r(1, 1)],
            reduced_den: vec![r(1, 1)],
        },
    );
    assert_rust_and_lean_accept("eq_lim_ok", &lim_ok);
    let mut lim_bad = lim_ok;
    lim_bad.claim.conclusion = Conclusion::RatLimitValue { value: r(5, 1) };
    assert!(verify_certificate(&lim_bad, &lim_bad.claim, &budget).is_err());

    let lean_rejects = "\
import OdePolyCert
import RatLimitCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_ode_limit_mutations :
    checkOdePolyIvp (i 0) (i 1) (i 1) [i 0, i 1] [i (-1), i 1] (i 1) (i 1) = false ∧
    checkRatLimitFinite [i (-4), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 5) 1 = false := by
  decide
";
    run_lean_snippet("reject_ode_limit", lean_rejects);
}

#[test]
fn func_extrema_and_laplace_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let ext_ok = env(
        CertExpr::PolyFunction {
            poly: vec![r(0, 1), r(-3, 1), r(0, 1), r(1, 1)],
        },
        Conclusion::FuncFeaturePoint {
            x0: r(1, 1),
            y0: r(-2, 1),
            feature_kind: FuncFeatureKind::LocalMin,
        },
        Witness::FuncExtremaQ { x0: r(1, 1) },
    );
    assert_rust_and_lean_accept("eq_ext_ok", &ext_ok);
    let mut ext_bad = ext_ok;
    ext_bad.claim.conclusion = Conclusion::FuncFeaturePoint {
        x0: r(1, 1),
        y0: r(-2, 1),
        feature_kind: FuncFeatureKind::LocalMax,
    };
    assert!(verify_certificate(&ext_bad, &ext_bad.claim, &budget).is_err());

    let lap_ok = env(
        CertExpr::LaplacePoly {
            time_poly: vec![r(3, 1), r(-2, 1), r(1, 1)],
        },
        Conclusion::LaplacePolyCoeffs {
            laplace_coeffs: vec![r(3, 1), r(-2, 1), r(2, 1)],
        },
        Witness::LaplacePolyQ {
            time_poly: vec![r(3, 1), r(-2, 1), r(1, 1)],
        },
    );
    assert_rust_and_lean_accept("eq_lap_ok", &lap_ok);
    let mut lap_bad = lap_ok;
    lap_bad.claim.conclusion = Conclusion::LaplacePolyCoeffs {
        laplace_coeffs: vec![r(3, 1), r(-2, 1), r(1, 1)],
    };
    assert!(verify_certificate(&lap_bad, &lap_bad.claim, &budget).is_err());

    let lean_rejects = "\
import FuncAnalysisCert
import LaplaceCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_ext_lap_mutations :
    checkFuncFeature [i 0, i (-3), i 0, i 1] (i 1) (i (-2)) .localMax = false ∧
    checkLaplacePoly [i 3, i (-2), i 1] [i 3, i (-2), i 1] = false := by
  decide
";
    run_lean_snippet("reject_ext_lap", lean_rejects);
}

#[test]
fn combinatorics_and_bezout_gcd_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let comb_ok = env(
        CertExpr::Combinatorics {
            comb_op: CombOp::Choose,
            n: 10,
            k: 4,
        },
        Conclusion::CombValue {
            decimal: "210".to_owned(),
        },
        Witness::CombinatoricsQ {
            decimal: "210".to_owned(),
        },
    );
    assert_rust_and_lean_accept("eq_comb_ok", &comb_ok);
    let mut comb_bad = comb_ok;
    comb_bad.claim.conclusion = Conclusion::CombValue {
        decimal: "211".to_owned(),
    };
    assert!(verify_certificate(&comb_bad, &comb_bad.claim, &budget).is_err());

    let gcd_ok = env_base(
        CertExpr::GcdPair { a: 48, b: 18 },
        BaseSet::Integers,
        Conclusion::GcdValue { gcd: 6 },
        Witness::NumberTheoryQ {
            gcd: 6,
            bezout_u: -1,
            bezout_v: 3,
        },
    );
    assert_rust_and_lean_accept("eq_gcd_ok", &gcd_ok);
    let mut gcd_bad = gcd_ok;
    gcd_bad.claim.conclusion = Conclusion::GcdValue { gcd: 3 };
    assert!(verify_certificate(&gcd_bad, &gcd_bad.claim, &budget).is_err());

    let lean_rejects = "\
import CombinatoricsCert
import ModularArithCert
open RustMath.Cert
theorem reject_comb_gcd_mutations :
    checkComb .choose 10 4 211 = false ∧
    checkBezoutGcd 48 18 3 (-1) 3 = false := by
  decide
";
    run_lean_snippet("reject_comb_gcd", lean_rejects);
}
