//! Differential Rust-vs-Lean4 checker agreement across the foundational routes:
//! `PolyRootSetQ`, `RationalCancelQ`, `PolySignIntervalQ`, `ParametricLinearQ`,
//! `PolyDivQ`, `PolyDerivQ`, and `PolyIntegralQ`.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertBound, CertExpr, CertInterval, CertRat, CertRelOp,
    CertificateEnvelope, Claim, Completeness, Conclusion, ParamDegenerateOutcome,
    ParamExceptionalBranch, RootFactor, Verdict, Witness, export_certificate_lean,
    verify_certificate,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn vx() -> CertExpr {
    CertExpr::Var {
        name: "x".to_owned(),
    }
}

fn vp() -> CertExpr {
    CertExpr::Var {
        name: "a".to_owned(),
    }
}

fn rat(n: i64) -> CertExpr {
    CertExpr::Rat { value: r(n, 1) }
}

fn pow_x(exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(vx()),
        exp,
    }
}

fn sub(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn add(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn mul(a: CertExpr, b: CertExpr) -> CertExpr {
    CertExpr::Mul {
        left: Box::new(a),
        right: Box::new(b),
    }
}

fn env_x(
    problem: CertExpr,
    base_set: BaseSet,
    restrictions: Vec<CertExpr>,
    conclusion: Conclusion,
    witness: Witness,
) -> CertificateEnvelope {
    CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem,
            targets: vec!["x".to_owned()],
            base_set,
            domain_restrictions: restrictions,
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
    let tmp = std::env::temp_dir().join(format!("rustmath_core_eq_{name}.lean"));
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

#[test]
fn poly_root_set_agrees_between_rust_and_lean() {
    let budget = Budget::default();
    let root_ok = env_x(
        CertExpr::Eq {
            lhs: Box::new(sub(pow_x(2), rat(1))),
            rhs: Box::new(rat(0)),
        },
        BaseSet::Reals,
        Vec::new(),
        Conclusion::RootSet {
            roots: vec![r(-1, 1), r(1, 1)],
        },
        Witness::PolyRootSetQ {
            leading: r(1, 1),
            factors: vec![
                RootFactor {
                    root: r(-1, 1),
                    multiplicity: 1,
                },
                RootFactor {
                    root: r(1, 1),
                    multiplicity: 1,
                },
            ],
        },
    );
    check_accept("core_roots_ok", &root_ok);
    let mut root_bad = root_ok;
    root_bad.claim.conclusion = Conclusion::RootSet {
        roots: vec![r(1, 1)],
    };
    assert!(verify_certificate(&root_bad, &root_bad.claim, &budget).is_err());

    let lean_reject = "\
import PolyRootCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_core_roots :
    checkPolyRootSet (.sub (.pow .var 2) (.const (i 1))) (.const (i 0)) (i 1)
      [⟨i (-1), 1⟩, ⟨i 1, 1⟩] [i 1] = false := by decide
";
    run_lean("reject_core_roots", lean_reject);
}

#[test]
fn rational_cancel_agrees_between_rust_and_lean() {
    let budget = Budget::default();
    let x_m1 = sub(vx(), rat(1));
    let x_p1 = add(vx(), rat(1));
    let div_expr = CertExpr::Div {
        num: Box::new(sub(pow_x(2), rat(1))),
        den: Box::new(x_m1.clone()),
    };
    let cancel_ok = env_x(
        CertExpr::Eq {
            lhs: Box::new(div_expr.clone()),
            rhs: Box::new(x_p1.clone()),
        },
        BaseSet::Reals,
        vec![CertExpr::Neq {
            lhs: Box::new(x_m1),
            rhs: Box::new(rat(0)),
        }],
        Conclusion::Identity {
            lhs: div_expr,
            rhs: x_p1,
        },
        Witness::RationalCancelQ {
            denom_coeffs: vec![r(-1, 1), r(1, 1)],
            quotient_coeffs: vec![r(1, 1), r(1, 1)],
        },
    );
    check_accept("core_cancel_ok", &cancel_ok);
    let mut cancel_no_guard = cancel_ok;
    cancel_no_guard.claim.domain_restrictions.clear();
    assert!(verify_certificate(&cancel_no_guard, &cancel_no_guard.claim, &budget).is_err());

    let lean_reject = "\
import RationalCancelCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_core_cancel :
    checkRationalCancel (.sub (.pow .var 2) (.const (i 1))) (.sub .var (.const (i 1)))
      (.add .var (.const (i 2))) [i (-1), i 1] [i 2, i 1] = false := by decide
";
    run_lean("reject_core_cancel", lean_reject);
}

#[test]
fn poly_div_and_deriv_agree_between_rust_and_lean() {
    let x3_m1 = sub(pow_x(3), rat(1));
    let x_m1 = sub(vx(), rat(1));
    let div_ok = env_x(
        CertExpr::Div {
            num: Box::new(x3_m1.clone()),
            den: Box::new(x_m1.clone()),
        },
        BaseSet::Rationals,
        vec![CertExpr::Neq {
            lhs: Box::new(x_m1),
            rhs: Box::new(rat(0)),
        }],
        Conclusion::PolyDivision {
            quotient: add(add(pow_x(2), vx()), rat(1)),
            remainder: rat(0),
        },
        Witness::PolyDivQ {
            divisor_coeffs: vec![r(-1, 1), r(1, 1)],
            quotient_coeffs: vec![r(1, 1), r(1, 1), r(1, 1)],
            remainder_coeffs: Vec::new(),
        },
    );
    check_accept("core_div_ok", &div_ok);

    let deriv_ok = env_x(
        x3_m1,
        BaseSet::Reals,
        Vec::new(),
        Conclusion::PolyDerivative {
            order: 1,
            derivative: mul(rat(3), pow_x(2)),
        },
        Witness::PolyDerivQ {
            input_coeffs: vec![r(-1, 1), r(0, 1), r(0, 1), r(1, 1)],
            deriv_coeffs: vec![r(0, 1), r(0, 1), r(3, 1)],
        },
    );
    check_accept("core_deriv_ok", &deriv_ok);

    let lean_rejects = "\
import PolyDivCert
import PolyDerivCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_core_dd :
    checkPolyDiv (.sub (.pow .var 3) (.const (i 1))) (.sub .var (.const (i 1)))
      (.add (.pow .var 2) (.const (i 1))) (.const (i 0)) [i (-1), i 1] [i 1, i 0, i 1] [] = false ∧
    checkPolyDeriv 1 (.sub (.pow .var 3) (.const (i 1))) (.mul (.const (i 2)) (.pow .var 2))
      [i (-1), i 0, i 0, i 1] [i 0, i 0, i 2] = false := by decide
";
    run_lean("reject_core_dd", lean_rejects);
}

#[test]
fn poly_integral_agrees_between_rust_and_lean() {
    let budget = Budget::default();
    let def_int_ok = env_x(
        mul(rat(3), pow_x(2)),
        BaseSet::Reals,
        Vec::new(),
        Conclusion::PolyDefiniteIntegral {
            lower: r(0, 1),
            upper: r(2, 1),
            value: r(8, 1),
        },
        Witness::PolyIntegralQ {
            integrand_coeffs: vec![r(0, 1), r(0, 1), r(3, 1)],
            antideriv_coeffs: vec![r(0, 1), r(0, 1), r(0, 1), r(1, 1)],
        },
    );
    check_accept("core_int_ok", &def_int_ok);
    let mut int_bad = def_int_ok;
    int_bad.claim.conclusion = Conclusion::PolyDefiniteIntegral {
        lower: r(0, 1),
        upper: r(2, 1),
        value: r(7, 1),
    };
    assert!(verify_certificate(&int_bad, &int_bad.claim, &budget).is_err());

    let lean_reject = "\
import PolyIntegralCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_core_int :
    checkPolyDefinite (.mul (.const (i 3)) (.pow .var 2)) (i 0) (i 2) (i 7)
      [i 0, i 0, i 3] [i 0, i 0, i 0, i 1] = false := by decide
";
    run_lean("reject_core_int", lean_reject);
}

#[test]
fn poly_ineq_agrees_between_rust_and_lean() {
    let budget = Budget::default();
    let bound = |v, closed| CertBound {
        value: Some(r(v, 1)),
        closed,
    };
    let ineq_ok = env_x(
        CertExpr::Ineq {
            rel: CertRelOp::Lt,
            lhs: Box::new(pow_x(2)),
            rhs: Box::new(rat(4)),
        },
        BaseSet::Reals,
        Vec::new(),
        Conclusion::IntervalSet {
            intervals: vec![CertInterval {
                lower: bound(-2, false),
                upper: bound(2, false),
            }],
        },
        Witness::PolySignIntervalQ {
            leading: r(1, 1),
            factors: vec![
                RootFactor {
                    root: r(-2, 1),
                    multiplicity: 1,
                },
                RootFactor {
                    root: r(2, 1),
                    multiplicity: 1,
                },
            ],
        },
    );
    check_accept("core_ineq_ok", &ineq_ok);
    let mut ineq_bad = ineq_ok;
    ineq_bad.claim.conclusion = Conclusion::IntervalSet {
        intervals: vec![CertInterval {
            lower: bound(-2, true),
            upper: bound(2, true),
        }],
    };
    assert!(verify_certificate(&ineq_bad, &ineq_bad.claim, &budget).is_err());

    let lean_reject = "\
import PolyIneqCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_core_ineq :
    checkPolyIneq .lt (.pow .var 2) (.const (i 4)) (i 1) [⟨i (-2), 1⟩, ⟨i 2, 1⟩]
      [⟨⟨some (i (-2)), true⟩, ⟨some (i 2), true⟩⟩] = false := by decide
";
    run_lean("reject_core_ineq", lean_reject);
}

#[test]
fn parametric_linear_agrees_between_rust_and_lean() {
    let budget = Budget::default();
    let param_ok = env_x(
        CertExpr::Eq {
            lhs: Box::new(mul(vp(), vx())),
            rhs: Box::new(rat(0)),
        },
        BaseSet::Reals,
        Vec::new(),
        Conclusion::ParametricLinear {
            param: "a".to_owned(),
            generic_root: rat(0),
            exceptional: vec![ParamExceptionalBranch {
                param_value: r(0, 1),
                outcome: ParamDegenerateOutcome::AllBaseSet,
            }],
        },
        Witness::ParametricLinearQ {
            a_leading: r(1, 1),
            a_factors: vec![RootFactor {
                root: r(0, 1),
                multiplicity: 1,
            }],
            d_cofactor: vec![r(0, 1), r(1, 1)],
        },
    );
    check_accept("core_param_ok", &param_ok);
    let mut param_bad = param_ok;
    param_bad.claim.conclusion = Conclusion::ParametricLinear {
        param: "a".to_owned(),
        generic_root: rat(0),
        exceptional: vec![ParamExceptionalBranch {
            param_value: r(0, 1),
            outcome: ParamDegenerateOutcome::NoSolution,
        }],
    };
    assert!(verify_certificate(&param_bad, &param_bad.claim, &budget).is_err());

    let lean_reject = "\
import ParametricLinearCert
open RustMath.Cert
private def i (n : Int) : RatQ := RatQ.ofInt n
theorem reject_core_param :
    checkParametricLinear (.mul .param .varX) (.const (i 0)) (.const (i 0)) (.const (i 1))
      [⟨i 0, .noSolution⟩] (i 1) [⟨i 0, 1⟩] [i 0, i 1] = false := by decide
";
    run_lean("reject_core_param", lean_reject);
}
