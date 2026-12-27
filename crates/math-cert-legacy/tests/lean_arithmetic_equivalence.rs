//! Differential structural equivalence harness between Rust Micro-TCB arithmetic (`rat.rs`,
//! `rat_interval.rs`) and the Lean 4 models (`PolyIdentity.lean`, `RatIntervalCert.lean`).
//!
//! When `RUSTMATH_LEAN_BIN` and `RUSTMATH_LEAN_PATH` are set, the generated theorems asserting
//! exact canonical structural equality (`=`, not merely `Equiv`) are verified by the Lean 4 kernel.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_cert_legacy::lean_export::lean_rational;
use math_cert_legacy::{Budget, CertExpr, CertRat, ClosedRatInterval, ExactRat, normalize_poly_q};

fn q(num: i64, den: i64) -> ExactRat {
    CertRat::new(num, den).to_exact(64).unwrap()
}

fn check_lean_file(name: &str, source: &str) {
    assert!(source.contains("by decide"));
    let (Ok(bin), Ok(path)) = (
        std::env::var("RUSTMATH_LEAN_BIN"),
        std::env::var("RUSTMATH_LEAN_PATH"),
    ) else {
        return;
    };
    let tmp = std::env::temp_dir().join(format!("rustmath_equiv_{name}.lean"));
    std::fs::write(&tmp, source).unwrap();
    let out = std::process::Command::new(&bin)
        .env("LEAN_PATH", &path)
        .arg(&tmp)
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "Lean 4 kernel rejected equivalence proof `{name}`:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn rust_exact_rat_matches_lean_ratq_structurally_on_100_pairs() {
    let sample = [
        q(-5, 3),
        q(-3, 2),
        q(-1, 1),
        q(-1, 6),
        q(0, 1),
        q(1, 4),
        q(2, 3),
        q(1, 1),
        q(5, 4),
        q(7, 6),
    ];
    let mut lines = vec![
        "import PolyIdentity".to_owned(),
        "open RustMath.Cert".to_owned(),
        "private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩".to_owned(),
    ];
    let mut idx = 0_usize;
    for a in &sample {
        let a_l = lean_rational(a);
        let neg_l = lean_rational(&a.neg());
        lines.push(format!(
            "theorem eq_neg_{idx} : RatQ.neg ({a_l}) = ({neg_l}) := by decide"
        ));
        idx += 1;
        for b in &sample {
            let b_l = lean_rational(b);
            let add_l = lean_rational(&a.checked_add(b, 64).unwrap());
            let sub_l = lean_rational(&a.checked_sub(b, 64).unwrap());
            let mul_l = lean_rational(&a.checked_mul(b, 64).unwrap());
            lines.push(format!(
                "theorem eq_bin_{idx} : RatQ.add ({a_l}) ({b_l}) = ({add_l}) ∧ RatQ.sub ({a_l}) ({b_l}) = ({sub_l}) ∧ RatQ.mul ({a_l}) ({b_l}) = ({mul_l}) := by decide"
            ));
            idx += 1;
        }
    }
    assert_eq!(idx, 110);
    check_lean_file("rat_100_pairs", &lines.join("\n"));
}

#[test]
fn rust_closed_rat_interval_matches_lean_model_structurally_on_25_pairs() {
    let budget = Budget::default();
    let intervals = [
        ClosedRatInterval::new(q(-5, 2), q(-1, 2)).unwrap(),
        ClosedRatInterval::new(q(-3, 2), q(2, 1)).unwrap(),
        ClosedRatInterval::new(q(0, 1), q(3, 2)).unwrap(),
        ClosedRatInterval::new(q(1, 3), q(5, 3)).unwrap(),
        ClosedRatInterval::point(q(-2, 3)),
    ];
    let fmt_iv = |iv: &ClosedRatInterval| {
        format!(
            "(⟨{}, {}⟩ : ClosedRatInterval)",
            lean_rational(iv.lo()),
            lean_rational(iv.hi())
        )
    };
    let mut lines = vec![
        "import RatIntervalCert".to_owned(),
        "open RustMath.Cert".to_owned(),
        "private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩".to_owned(),
    ];
    let mut idx = 0_usize;
    for a in &intervals {
        let a_l = fmt_iv(a);
        let dj = a.is_disjoint_from_zero();
        lines.push(format!(
            "theorem iv_dj_{idx} : intervalDisjointZero {a_l} = {dj} := by decide"
        ));
        idx += 1;
        for b in &intervals {
            let b_l = fmt_iv(b);
            let add_l = fmt_iv(&a.checked_add(b, &budget).unwrap());
            let sub_l = fmt_iv(&a.checked_sub(b, &budget).unwrap());
            let mul_l = fmt_iv(&a.checked_mul(b, &budget).unwrap());
            lines.push(format!(
                "theorem iv_bin_{idx} : intervalAdd {a_l} {b_l} = {add_l} ∧ intervalSub {a_l} {b_l} = {sub_l} ∧ intervalMul {a_l} {b_l} = {mul_l} := by decide"
            ));
            idx += 1;
        }
    }
    assert_eq!(idx, 30);
    check_lean_file("interval_25_pairs", &lines.join("\n"));
}

fn fmt_cert_expr_lean(expr: &CertExpr) -> String {
    match expr {
        CertExpr::Rat { value } => {
            let ex = value.to_exact(64).unwrap();
            format!("PolyExpr.const ({})", lean_rational(&ex))
        }
        CertExpr::Var { .. } => "PolyExpr.var".to_owned(),
        CertExpr::Add { left, right } => format!(
            "PolyExpr.add ({}) ({})",
            fmt_cert_expr_lean(left),
            fmt_cert_expr_lean(right)
        ),
        CertExpr::Sub { left, right } => format!(
            "PolyExpr.sub ({}) ({})",
            fmt_cert_expr_lean(left),
            fmt_cert_expr_lean(right)
        ),
        CertExpr::Mul { left, right } => format!(
            "PolyExpr.mul ({}) ({})",
            fmt_cert_expr_lean(left),
            fmt_cert_expr_lean(right)
        ),
        CertExpr::Pow { base, exp } => {
            format!("PolyExpr.pow ({}) {exp}", fmt_cert_expr_lean(base))
        }
        other => panic!("unexpected poly expr node: {other:?}"),
    }
}

fn sample_poly_exprs() -> Vec<CertExpr> {
    let x = || CertExpr::Var {
        name: "x".to_owned(),
    };
    let c = |n: i64, d: i64| CertExpr::Rat {
        value: CertRat::new(n, d),
    };
    let add = |l: CertExpr, r: CertExpr| CertExpr::Add {
        left: Box::new(l),
        right: Box::new(r),
    };
    let sub = |l: CertExpr, r: CertExpr| CertExpr::Sub {
        left: Box::new(l),
        right: Box::new(r),
    };
    let mul = |l: CertExpr, r: CertExpr| CertExpr::Mul {
        left: Box::new(l),
        right: Box::new(r),
    };
    let pow = |b: CertExpr, exp: u32| CertExpr::Pow {
        base: Box::new(b),
        exp,
    };
    vec![
        pow(sub(mul(c(1, 2), x()), c(1, 3)), 3),
        sub(
            pow(add(x(), c(1, 1)), 2),
            add(pow(x(), 2), add(mul(c(2, 1), x()), c(1, 1))),
        ),
        mul(
            add(sub(mul(c(2, 3), pow(x(), 2)), mul(c(1, 4), x())), c(5, 6)),
            add(mul(c(3, 2), x()), c(1, 1)),
        ),
        pow(sub(x(), c(2, 1)), 4),
    ]
}

#[test]
fn rust_normalize_poly_q_matches_lean_normalize_structurally() {
    let exprs = sample_poly_exprs();
    let budget = Budget::default();
    let mut lines = vec![
        "import PolyIdentity".to_owned(),
        "open RustMath.Cert".to_owned(),
        "private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩".to_owned(),
    ];
    for (idx, expr) in exprs.iter().enumerate() {
        let coeffs = normalize_poly_q(expr, "x", &budget).unwrap();
        let coeff_lits: Vec<String> = coeffs.iter().map(lean_rational).collect();
        let e_lean = fmt_cert_expr_lean(expr);
        lines.push(format!(
            "theorem poly_eq_{idx} : normalize ({e_lean}) = [{}] := by decide",
            coeff_lits.join(", ")
        ));
    }
    check_lean_file("poly_q_normalize", &lines.join("\n"));
}
