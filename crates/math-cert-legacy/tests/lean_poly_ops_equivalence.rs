//! Differential Rust-vs-Lean4 checker agreement harness for polynomial division,
//! higher-order differentiation, and definite FTC integration (`v5.4.0` boundary).
//!
//! Runs identical positive and mutated claims through both `math-cert-legacy` and the Lean 4
//! models (`PolyDivCert`, `PolyDerivCert`, `PolyIntegralCert`) and asserts zero discrepancies.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::{
    BaseSet, Budget, CERT_VERSION, CertExpr, CertRat, CertificateEnvelope, Claim, Completeness,
    Conclusion, Verdict, Witness, export_certificate_lean, verify_certificate,
};

fn r(num: i64, den: i64) -> CertRat {
    CertRat::new(num, den)
}

fn x() -> CertExpr {
    CertExpr::Var {
        name: "x".to_owned(),
    }
}

fn c(num: i64, den: i64) -> CertExpr {
    CertExpr::Rat { value: r(num, den) }
}

fn add(left: CertExpr, right: CertExpr) -> CertExpr {
    CertExpr::Add {
        left: Box::new(left),
        right: Box::new(right),
    }
}

fn sub(left: CertExpr, right: CertExpr) -> CertExpr {
    CertExpr::Sub {
        left: Box::new(left),
        right: Box::new(right),
    }
}

fn mul(left: CertExpr, right: CertExpr) -> CertExpr {
    CertExpr::Mul {
        left: Box::new(left),
        right: Box::new(right),
    }
}

fn pow(base: CertExpr, exp: u32) -> CertExpr {
    CertExpr::Pow {
        base: Box::new(base),
        exp,
    }
}

fn run_lean_snippet(name: &str, source: &str) {
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_polyops_{name}.lean"));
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

#[test]
fn poly_div_and_mutation_agree_between_rust_and_lean_kernel() {
    // (x^3 - 1) / (x - 1) = x^2 + x + 1, R = 0
    let a = sub(pow(x(), 3), c(1, 1));
    let b = sub(x(), c(1, 1));
    let q = add(add(pow(x(), 2), x()), c(1, 1));
    let rem = c(0, 1);
    let env = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: CertExpr::Div {
                num: Box::new(a),
                den: Box::new(b.clone()),
            },
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Rationals,
            domain_restrictions: vec![CertExpr::Neq {
                lhs: Box::new(b),
                rhs: Box::new(c(0, 1)),
            }],
            assumptions: Vec::new(),
            conclusion: Conclusion::PolyDivision {
                quotient: q,
                remainder: rem,
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyDivQ {
            divisor_coeffs: vec![r(-1, 1), r(1, 1)],
            quotient_coeffs: vec![r(1, 1), r(1, 1), r(1, 1)],
            remainder_coeffs: Vec::new(),
        },
    };
    let budget = Budget::default();
    assert_eq!(
        verify_certificate(&env, &env.claim, &budget),
        Ok(Verdict::Accepted)
    );
    let lean_ok = export_certificate_lean(&env, "div_cube_ok", &budget).unwrap();
    run_lean_snippet("div_cube_ok", &lean_ok);

    // Mutate remainder from 0 to 1 -> both Rust and Lean must reject
    let mut bad = env.clone();
    bad.claim.conclusion = Conclusion::PolyDivision {
        quotient: add(add(pow(x(), 2), x()), c(1, 1)),
        remainder: c(1, 1),
    };
    assert!(verify_certificate(&bad, &bad.claim, &budget).is_err());
    let lean_bad = "\
import PolyDivCert
open RustMath.Cert
theorem div_cube_bad :
    checkPolyDiv (.sub (.pow .var 3) (.const (RatQ.ofInt 1)))
      (.sub .var (.const (RatQ.ofInt 1)))
      (.add (.add (.pow .var 2) .var) (.const (RatQ.ofInt 1)))
      (.const (RatQ.ofInt 1))
      [RatQ.ofInt (-1), RatQ.ofInt 1]
      [RatQ.ofInt 1, RatQ.ofInt 1, RatQ.ofInt 1]
      [RatQ.ofInt 1] = false := by decide
";
    run_lean_snippet("div_cube_bad", lean_bad);
}

#[test]
fn poly_higher_deriv_and_definite_integral_agree_between_rust_and_lean() {
    let budget = Budget::default();
    // d^2/dx^2 (1/2 * x^4 - x^2 + 3) = 6*x^2 - 2
    let p = add(sub(mul(c(1, 2), pow(x(), 4)), pow(x(), 2)), c(3, 1));
    let d2 = sub(mul(c(6, 1), pow(x(), 2)), c(2, 1));
    let env_d2 = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: p,
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::PolyDerivative {
                order: 2,
                derivative: d2,
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyDerivQ {
            input_coeffs: vec![r(3, 1), r(0, 1), r(-1, 1), r(0, 1), r(1, 2)],
            deriv_coeffs: vec![r(-2, 1), r(0, 1), r(6, 1)],
        },
    };
    assert_eq!(
        verify_certificate(&env_d2, &env_d2.claim, &budget),
        Ok(Verdict::Accepted)
    );
    let lean_d2 = export_certificate_lean(&env_d2, "deriv_order2_ok", &budget).unwrap();
    run_lean_snippet("deriv_order2_ok", &lean_d2);

    // integral_{-1}^{2} (3*x^2 - 2*x) dx = [x^3 - x^2]_{-1}^{2} = (8 - 4) - (-1 - 1) = 6
    let integrand = sub(mul(c(3, 1), pow(x(), 2)), mul(c(2, 1), x()));
    let env_int = CertificateEnvelope {
        version: CERT_VERSION,
        claim: Claim {
            problem: integrand,
            targets: vec!["x".to_owned()],
            base_set: BaseSet::Reals,
            domain_restrictions: Vec::new(),
            assumptions: Vec::new(),
            conclusion: Conclusion::PolyDefiniteIntegral {
                lower: r(-1, 1),
                upper: r(2, 1),
                value: r(6, 1),
            },
            completeness: Completeness::Complete,
        },
        witness: Witness::PolyIntegralQ {
            integrand_coeffs: vec![r(0, 1), r(-2, 1), r(3, 1)],
            antideriv_coeffs: vec![r(0, 1), r(0, 1), r(-1, 1), r(1, 1)],
        },
    };
    assert_eq!(
        verify_certificate(&env_int, &env_int.claim, &budget),
        Ok(Verdict::Accepted)
    );
    let lean_int = export_certificate_lean(&env_int, "ftc_signed_ok", &budget).unwrap();
    run_lean_snippet("ftc_signed_ok", &lean_int);
}
