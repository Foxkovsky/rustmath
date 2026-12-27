//! Differential Rust-vs-Lean4 checker agreement across 12 extended Micro-TCB routes:
//! `MatrixEigenQ`, `MatrixDecompQ`, `MatrixRowStepQ`, `ConicCheckQ`, `TaylorPolyQ`,
//! `VectorAlgebraQ`, `ComplexArithQ`, `GradPartialQ`, `ImplicitDerivQ`,
//! `NonlinearSystemQ`, `PolyAreaSplitQ`, and `OdeSystemQ`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertComplex, CertComplexExpr, CertExpr, CertRat,
    CertificateEnvelope, Claim, Completeness, Conclusion, ConicCoeffs, ConicFamily, MvTerm,
    RowOpSpec, Verdict, Witness, export_certificate_lean, verify_certificate,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn env(problem: CertExpr, conclusion: Conclusion, witness: Witness) -> CertificateEnvelope {
    env_comp(problem, Completeness::Complete, conclusion, witness)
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

fn run_lean(name: &str, source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_ext_eq_{name}.lean"));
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

fn circle_terms() -> Vec<MvTerm> {
    vec![
        MvTerm {
            coeff: r(1, 1),
            exps: vec![2, 0],
        },
        MvTerm {
            coeff: r(1, 1),
            exps: vec![0, 2],
        },
        MvTerm {
            coeff: r(-25, 1),
            exps: vec![0, 0],
        },
    ]
}

#[test]
fn matrix_eigen_decomp_and_row_step_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let a = vec![vec![r(4, 1), r(1, 1)], vec![r(2, 1), r(3, 1)]];
    let eig_ok = env(
        CertExpr::Matrix { rows: a.clone() },
        Conclusion::MatrixEigenpair {
            eigenvalue: r(5, 1),
            eigenvector: vec![r(1, 1), r(1, 1)],
        },
        Witness::MatrixEigenQ { matrix: a },
    );
    check_accept("ext_eig_ok", &eig_ok);
    let mut eig_bad = eig_ok;
    eig_bad.claim.conclusion = Conclusion::MatrixEigenpair {
        eigenvalue: r(4, 1),
        eigenvector: vec![r(1, 1), r(1, 1)],
    };
    assert!(verify_certificate(&eig_bad, &eig_bad.claim, &budget).is_err());

    let lu_a = vec![vec![r(2, 1), r(1, 1)], vec![r(4, 1), r(5, 1)]];
    let lu_ok = env(
        CertExpr::Matrix { rows: lu_a.clone() },
        Conclusion::MatrixLuDecomp {
            p_mat: vec![vec![r(1, 1), r(0, 1)], vec![r(0, 1), r(1, 1)]],
            l_mat: vec![vec![r(1, 1), r(0, 1)], vec![r(2, 1), r(1, 1)]],
            u_mat: vec![vec![r(2, 1), r(1, 1)], vec![r(0, 1), r(3, 1)]],
        },
        Witness::MatrixDecompQ { matrix: lu_a },
    );
    check_accept("ext_lu_ok", &lu_ok);

    let after = vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-2, 1)]];
    let row_ok = env(
        CertExpr::MatrixRowOp {
            before: vec![vec![r(1, 1), r(2, 1)], vec![r(3, 1), r(4, 1)]],
            op_spec: RowOpSpec::AddMul {
                src: 0,
                dst: 1,
                factor: r(-3, 1),
            },
        },
        Conclusion::MatrixRowTransformed {
            after: after.clone(),
        },
        Witness::MatrixRowStepQ { after },
    );
    check_accept("ext_row_ok", &row_ok);

    let lean_rejects = "\
import MatrixEigenCert
import MatrixRowStepCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_mat_ext :
    checkMatrixEigen [[i 4, i 1], [i 2, i 3]] (i 4) [i 1, i 1] = false ∧
    checkMatrixRowStep 2 2 (.scale 0 (i 0)) [[i 1, i 2], [i 3, i 4]] [[i 0, i 0], [i 3, i 4]] = false := by
  decide
";
    run_lean("reject_mat_ext", lean_rejects);
}

#[test]
fn conic_and_taylor_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let coeffs = ConicCoeffs {
        a: r(1, 1),
        b: r(0, 1),
        c: r(4, 1),
        d: r(-2, 1),
        e: r(16, 1),
        f: r(1, 1),
    };
    let conic_ok = env(
        CertExpr::Conic {
            coeffs: coeffs.clone(),
        },
        Conclusion::ConicClass {
            family: ConicFamily::EllipseOrCircle,
            center: Some((r(1, 1), r(-2, 1))),
        },
        Witness::ConicCheckQ { coeffs },
    );
    check_accept("ext_conic_ok", &conic_ok);
    let mut conic_bad = conic_ok;
    conic_bad.claim.conclusion = Conclusion::ConicClass {
        family: ConicFamily::Hyperbola,
        center: Some((r(1, 1), r(-2, 1))),
    };
    assert!(verify_certificate(&conic_bad, &conic_bad.claim, &budget).is_err());

    let taylor_ok = env(
        CertExpr::TaylorPoly {
            poly: vec![r(5, 1), r(-1, 1), r(2, 1), r(1, 1)],
            x0: r(1, 1),
        },
        Conclusion::TaylorCoeffs {
            coeffs: vec![r(7, 1), r(6, 1), r(5, 1), r(1, 1)],
        },
        Witness::TaylorPolyQ {
            coeffs: vec![r(7, 1), r(6, 1), r(5, 1), r(1, 1)],
        },
    );
    check_accept("ext_taylor_ok", &taylor_ok);

    let lean_rejects = "\
import ConicSectionCert
import TaylorExpandCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_ct_ext :
    checkConicFamily ⟨i 1, i 0, i 4, i (-2), i 16, i 1⟩ .hyperbola = false ∧
    checkTaylorPoly [i 5, i (-1), i 2, i 1] (i 1) [i 7, i 6, i 10, i 1] = false := by
  decide
";
    run_lean("reject_ct_ext", lean_rejects);
}

fn cplx_mul_cert() -> CertificateEnvelope {
    let c = |re, im| CertComplex {
        re: r(re, 1),
        im: r(im, 1),
    };
    let mut cert = env(
        CertExpr::ComplexArith {
            expr: CertComplexExpr::Mul {
                left: Box::new(CertComplexExpr::Const { value: c(1, 2) }),
                right: Box::new(CertComplexExpr::Const { value: c(3, -4) }),
            },
        },
        Conclusion::ComplexValue { value: c(11, 2) },
        Witness::ComplexArithQ { value: c(11, 2) },
    );
    cert.claim.base_set = BaseSet::Complex;
    cert
}

#[test]
fn vector_and_complex_arith_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let u = vec![r(1, 1), r(2, 1), r(3, 1)];
    let v = vec![r(4, 1), r(5, 1), r(6, 1)];
    let vec_ok = env(
        CertExpr::VectorPair {
            u: u.clone(),
            v: v.clone(),
        },
        Conclusion::VectorCross3Value {
            vector: vec![r(-3, 1), r(6, 1), r(-3, 1)],
        },
        Witness::VectorAlgebraQ { u, v },
    );
    check_accept("ext_cross_ok", &vec_ok);

    let cplx_ok = cplx_mul_cert();
    check_accept("ext_cplx_ok", &cplx_ok);
    let mut cplx_bad = cplx_ok;
    cplx_bad.claim.conclusion = Conclusion::ComplexValue {
        value: CertComplex {
            re: r(11, 1),
            im: r(-2, 1),
        },
    };
    assert!(verify_certificate(&cplx_bad, &cplx_bad.claim, &budget).is_err());

    let lean_rejects = "\
import VectorAlgebraCert
import ComplexArithCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_vc_ext :
    checkVecCross3 [i 1, i 2, i 3] [i 4, i 5, i 6] [i 3, i 6, i (-3)] = false ∧
    checkComplexArith (.mul (.const ⟨i 1, i 2⟩) (.const ⟨i 3, i (-4)⟩)) ⟨i 11, i (-2)⟩ = false := by
  decide
";
    run_lean("reject_vc_ext", lean_rejects);
}

fn nonlinear_circle_line_cert() -> CertificateEnvelope {
    let line = vec![
        MvTerm {
            coeff: r(1, 1),
            exps: vec![1, 0],
        },
        MvTerm {
            coeff: r(-1, 1),
            exps: vec![0, 1],
        },
        MvTerm {
            coeff: r(1, 1),
            exps: vec![0, 0],
        },
    ];
    let tuples = vec![vec![r(-4, 1), r(-3, 1)], vec![r(3, 1), r(4, 1)]];
    env_comp(
        CertExpr::NonlinearPolySystem {
            arity: 2,
            equations: vec![circle_terms(), line],
        },
        Completeness::SoundOnly,
        Conclusion::NonlinearTuples {
            tuples: tuples.clone(),
        },
        Witness::NonlinearSystemQ { tuples },
    )
}

#[test]
fn multivar_gradient_implicit_and_nonlinear_agree_between_rust_and_lean() {
    let partials = vec![
        vec![MvTerm {
            coeff: r(2, 1),
            exps: vec![1, 0],
        }],
        vec![MvTerm {
            coeff: r(2, 1),
            exps: vec![0, 1],
        }],
    ];
    let grad_ok = env(
        CertExpr::MultivarPoly {
            arity: 2,
            terms: circle_terms(),
        },
        Conclusion::GradientPolys {
            partials: partials.clone(),
        },
        Witness::GradPartialQ { partials },
    );
    check_accept("ext_grad_ok", &grad_ok);

    let imp_ok = env(
        CertExpr::ImplicitCurve {
            terms: circle_terms(),
            x0: r(3, 1),
            y0: r(4, 1),
        },
        Conclusion::ImplicitSlope { slope: r(-3, 4) },
        Witness::ImplicitDerivQ { slope: r(-3, 4) },
    );
    check_accept("ext_imp_ok", &imp_ok);
    check_accept("ext_nl_ok", &nonlinear_circle_line_cert());

    let lean_rejects = "\
import ImplicitDerivCert
import NonlinearSystemCert
open RustMath.Cert
private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_multivar_ext :
    checkImplicitDeriv [⟨i 1, [2, 0]⟩, ⟨i 1, [0, 2]⟩, ⟨i (-25), [0, 0]⟩] (i 3) (i 4) (r 3 4) = false ∧
    checkNonlinearSystem 2 [[⟨i 1, [2, 0]⟩, ⟨i 1, [0, 2]⟩, ⟨i (-25), [0, 0]⟩]] [[i 3, i 5]] = false := by
  decide
";
    run_lean("reject_multivar_ext", lean_rejects);
}

#[test]
fn area_split_and_ode_system_agree_between_rust_and_lean() {
    let budget = Budget::default();
    let area_ok = env(
        CertExpr::PolyArea {
            poly: vec![r(0, 1), r(-1, 1), r(0, 1), r(1, 1)],
            lower: r(-2, 1),
            upper: r(2, 1),
        },
        Conclusion::PolyAreaValue { area: r(5, 1) },
        Witness::PolyAreaSplitQ {
            antideriv: vec![r(0, 1), r(0, 1), r(-1, 2), r(0, 1), r(1, 4)],
            nodes: vec![r(-2, 1), r(-1, 1), r(0, 1), r(1, 1), r(2, 1)],
            signs: vec![false, true, false, true],
        },
    );
    check_accept("ext_area_ok", &area_ok);
    let mut area_bad = area_ok;
    area_bad.claim.conclusion = Conclusion::PolyAreaValue { area: r(0, 1) };
    assert!(verify_certificate(&area_bad, &area_bad.claim, &budget).is_err());

    let sol = vec![vec![r(0, 1), r(0, 1), r(1, 1)], vec![r(1, 1), r(1, 1)]];
    let ode_sys_ok = env(
        CertExpr::OdeSystemConst {
            matrix: vec![vec![r(1, 1), r(2, 1)], vec![r(0, 1), r(-1, 1)]],
            forcing: vec![vec![r(-2, 1), r(0, 1), r(-1, 1)], vec![r(2, 1), r(1, 1)]],
        },
        Conclusion::OdeSystemPolySolution {
            solution_polys: sol.clone(),
        },
        Witness::OdeSystemQ {
            solution_polys: sol,
        },
    );
    check_accept("ext_odesys_ok", &ode_sys_ok);

    let lean_rejects = "\
import AreaSplitCert
import OdeSystemCert
open RustMath.Cert
private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_ao_ext :
    checkPolyAreaSplit [i 0, i (-1), i 0, i 1] [i 0, i 0, r (-1) 2, i 0, r 1 4]
      [i (-2), i (-1), i 0, i 1, i 2] [false, true, false, true] (i 0) = false ∧
    checkOdeSystem 2 [[i 1, i 2], [i 0, i (-1)]] [[i (-2), i 0, i (-1)], [i 2, i 1]]
      [[i 0, i 0, i 1], [i 2, i 1]] = false := by
  decide
";
    run_lean("reject_ao_ext", lean_rejects);
}
