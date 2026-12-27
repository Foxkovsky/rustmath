//! Deterministic Lean 4 proof-certificate exporter (`v5.2.0` pilot).
//!
//! Re-verifies every [`CertificateEnvelope`] through the Rust Micro-TCB first, then emits a
//! self-contained Lean 4 theorem module against `formal/lean/` that can be independently checked
//! by the Lean 4 kernel (`by decide`).

use std::fmt::Write as _;

use crate::check::verify_certificate;
use crate::rat::CertRat;
use crate::schema::{
    CertExpr, CertificateEnvelope, Conclusion, FuncFeatureKind, RatLimitTarget, Witness,
};
use crate::{Budget, CertError};

/// Verifies `envelope` and exports a self-contained Lean 4 proof theorem checking the same claim.
pub fn export_certificate_lean(
    envelope: &CertificateEnvelope,
    theorem_name: &str,
    budget: &Budget,
) -> Result<String, CertError> {
    if !is_valid_lean_ident(theorem_name) {
        return Err(CertError::MalformedEnvelope("invalid_lean_identifier"));
    }
    verify_certificate(envelope, &envelope.claim, budget)?;
    let (module, prop) = encode_route(
        &envelope.claim.problem,
        &envelope.claim.targets,
        &envelope.claim.conclusion,
        &envelope.witness,
        budget,
    )?;
    let mut out = String::new();
    let _ = writeln!(out, "import {module}");
    let _ = writeln!(out, "open RustMath.Cert");
    if prop.contains("r (") {
        let _ = writeln!(
            out,
            "private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩"
        );
    }
    let _ = writeln!(out, "theorem {theorem_name} : {prop} = true := by decide");
    Ok(out)
}

fn is_valid_lean_ident(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn encode_route(
    problem: &CertExpr,
    targets: &[String],
    conclusion: &Conclusion,
    witness: &Witness,
    budget: &Budget,
) -> Result<(&'static str, String), CertError> {
    if let Some(res) = encode_poly_series(problem, conclusion, witness)? {
        return Ok(res);
    }
    if let Some(res) = encode_matrix_routes(problem, conclusion, witness) {
        return Ok(res);
    }
    if let Some(res) = encode_ode_taylor(problem, conclusion, witness) {
        return Ok(res);
    }
    if let Some(res) = encode_vec_laplace(problem, conclusion, witness) {
        return Ok(res);
    }
    if let Some(res) = encode_sum_func(problem, conclusion, witness) {
        return Ok(res);
    }
    if let Some(res) = crate::lean_export_ext::encode_extended_route(problem, conclusion, witness)?
    {
        return Ok(res);
    }
    if let Some(res) =
        crate::lean_export_model::encode_model_route(problem, targets, conclusion, witness, budget)?
    {
        return Ok(res);
    }
    if let Some(res) = crate::lean_export_steps::encode_step_route(problem, conclusion, witness) {
        return Ok(res);
    }
    encode_rat_limit(problem, conclusion, witness)
}

fn encode_poly_series(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Result<Option<(&'static str, String)>, CertError> {
    match (problem, conclusion, witness) {
        (_, Conclusion::Identity { lhs, rhs }, Witness::PolyIdentityQ { coeffs }) => Ok(Some((
            "PolyIdentity",
            format!(
                "checkPolyIdentity ({}) ({}) {}",
                fmt_poly_expr(lhs)?,
                fmt_poly_expr(rhs)?,
                fmt_poly(coeffs)
            ),
        ))),
        (
            CertExpr::GeoSeries { first_term, ratio },
            Conclusion::GeoSeriesSum { sum },
            Witness::GeoSeriesQ { .. },
        ) => Ok(Some((
            "GeoSeriesCert",
            format!(
                "checkGeoSeries ({}) ({}) ({})",
                fmt_rat(first_term),
                fmt_rat(ratio),
                fmt_rat(sum)
            ),
        ))),
        _ => Ok(None),
    }
}

fn encode_matrix_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::Matrix { rows },
            Conclusion::MatrixEigenpair {
                eigenvalue,
                eigenvector,
            },
            Witness::MatrixEigenQ { .. },
        ) => Some((
            "MatrixEigenCert",
            format!(
                "checkMatrixEigen {} ({}) {}",
                fmt_mat(rows),
                fmt_rat(eigenvalue),
                fmt_poly(eigenvector)
            ),
        )),
        (
            CertExpr::Matrix { rows },
            Conclusion::MatrixLuDecomp {
                p_mat,
                l_mat,
                u_mat,
            },
            Witness::MatrixDecompQ { .. },
        ) => Some((
            "MatrixDecompCert",
            format!(
                "checkLuDecomp {} {} {} {}",
                fmt_mat(p_mat),
                fmt_mat(rows),
                fmt_mat(l_mat),
                fmt_mat(u_mat)
            ),
        )),
        (
            CertExpr::Matrix { rows },
            Conclusion::MatrixNullspaceVec { vector },
            Witness::MatrixDecompQ { .. },
        ) => Some((
            "MatrixDecompCert",
            format!("checkNullspaceVec {} {}", fmt_mat(rows), fmt_poly(vector)),
        )),
        _ => None,
    }
}

fn encode_ode_taylor(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::OdeLinearConst {
                a2,
                a1,
                a0,
                forcing,
                ic,
            },
            Conclusion::OdePolySolution { solution_coeffs },
            Witness::OdePolyQ { .. },
        ) => Some((
            "OdePolyCert",
            fmt_ode_call(a2, a1, a0, forcing, solution_coeffs, ic.as_ref()),
        )),
        (
            CertExpr::TaylorPoly { poly, x0 },
            Conclusion::TaylorCoeffs { coeffs },
            Witness::TaylorPolyQ { .. },
        ) => Some((
            "TaylorExpandCert",
            format!(
                "checkTaylorPoly {} ({}) {}",
                fmt_poly(poly),
                fmt_rat(x0),
                fmt_poly(coeffs)
            ),
        )),
        _ => None,
    }
}

fn encode_vec_laplace(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::VectorPair { u, v },
            Conclusion::VectorDotValue { value },
            Witness::VectorAlgebraQ { .. },
        ) => Some((
            "VectorAlgebraCert",
            format!(
                "checkVecDot {} {} ({})",
                fmt_poly(u),
                fmt_poly(v),
                fmt_rat(value)
            ),
        )),
        (
            CertExpr::VectorPair { u, v },
            Conclusion::VectorCross3Value { vector },
            Witness::VectorAlgebraQ { .. },
        ) => Some((
            "VectorAlgebraCert",
            format!(
                "checkVecCross3 {} {} {}",
                fmt_poly(u),
                fmt_poly(v),
                fmt_poly(vector)
            ),
        )),
        (
            CertExpr::LaplacePoly { time_poly },
            Conclusion::LaplacePolyCoeffs { laplace_coeffs },
            Witness::LaplacePolyQ { .. },
        ) => Some((
            "LaplaceCert",
            format!(
                "checkLaplacePoly {} {}",
                fmt_poly(time_poly),
                fmt_poly(laplace_coeffs)
            ),
        )),
        _ => None,
    }
}

fn fmt_ode_call(
    a2: &CertRat,
    a1: &CertRat,
    a0: &CertRat,
    forcing: &[CertRat],
    sol: &[CertRat],
    ic: Option<&(CertRat, CertRat)>,
) -> String {
    match ic {
        None => format!(
            "checkOdePoly ({}) ({}) ({}) {} {}",
            fmt_rat(a2),
            fmt_rat(a1),
            fmt_rat(a0),
            fmt_poly(forcing),
            fmt_poly(sol)
        ),
        Some((x0, y0)) => format!(
            "checkOdePolyIvp ({}) ({}) ({}) {} {} ({}) ({})",
            fmt_rat(a2),
            fmt_rat(a1),
            fmt_rat(a0),
            fmt_poly(forcing),
            fmt_poly(sol),
            fmt_rat(x0),
            fmt_rat(y0)
        ),
    }
}

fn encode_sum_func(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::FinitePolySum {
                term_poly,
                start,
                count,
            },
            Conclusion::FiniteSumValue { total },
            Witness::FiniteSumQ { telescoping_poly },
        ) => Some((
            "FiniteSumCert",
            format!(
                "checkFiniteSum {} {} ({start}) {count} ({})",
                fmt_poly(term_poly),
                fmt_poly(telescoping_poly),
                fmt_rat(total)
            ),
        )),
        (
            CertExpr::PolyFunction { poly },
            Conclusion::FuncFeaturePoint {
                x0,
                y0,
                feature_kind,
            },
            Witness::FuncExtremaQ { .. },
        ) => {
            let k = match feature_kind {
                FuncFeatureKind::LocalMin => ".localMin",
                FuncFeatureKind::LocalMax => ".localMax",
                FuncFeatureKind::Inflection => ".inflection",
            };
            Some((
                "FuncAnalysisCert",
                format!(
                    "checkFuncFeature {} ({}) ({}) {k}",
                    fmt_poly(poly),
                    fmt_rat(x0),
                    fmt_rat(y0)
                ),
            ))
        }
        _ => None,
    }
}

fn encode_rat_limit(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Result<(&'static str, String), CertError> {
    match (problem, conclusion, witness) {
        (
            CertExpr::RationalLimit { num, den, target },
            Conclusion::RatLimitValue { value },
            Witness::RatLimitQ {
                multiplicity,
                reduced_num,
                reduced_den,
            },
        ) => match target {
            RatLimitTarget::Finite { x0 } => Ok((
                "RatLimitCert",
                format!(
                    "checkRatLimitFinite {} {} {} {} ({}) ({}) {multiplicity}",
                    fmt_poly(num),
                    fmt_poly(den),
                    fmt_poly(reduced_num),
                    fmt_poly(reduced_den),
                    fmt_rat(x0),
                    fmt_rat(value)
                ),
            )),
            RatLimitTarget::Infinity => Ok((
                "RatLimitCert",
                format!(
                    "checkRatLimitInf {} {} ({})",
                    fmt_poly(num),
                    fmt_poly(den),
                    fmt_rat(value)
                ),
            )),
        },
        _ => Err(CertError::UnsupportedRoute),
    }
}

pub(crate) fn fmt_rat(rat: &CertRat) -> String {
    if rat.den == 1 {
        format!("RatQ.ofInt ({})", rat.num)
    } else {
        format!("r ({}) {}", rat.num, rat.den)
    }
}

pub(crate) fn fmt_poly(coeffs: &[CertRat]) -> String {
    let items: Vec<String> = coeffs.iter().map(fmt_rat).collect();
    format!("[{}]", items.join(", "))
}

pub(crate) fn fmt_mat(rows: &[Vec<CertRat>]) -> String {
    let items: Vec<String> = rows.iter().map(|row| fmt_poly(row)).collect();
    format!("[{}]", items.join(", "))
}

pub(crate) fn fmt_poly_expr(expr: &CertExpr) -> Result<String, CertError> {
    match expr {
        CertExpr::Rat { value } => Ok(format!("PolyExpr.const ({})", fmt_rat(value))),
        CertExpr::Var { .. } => Ok("PolyExpr.var".to_owned()),
        CertExpr::Add { left, right } => Ok(format!(
            "PolyExpr.add ({}) ({})",
            fmt_poly_expr(left)?,
            fmt_poly_expr(right)?
        )),
        CertExpr::Sub { left, right } => Ok(format!(
            "PolyExpr.sub ({}) ({})",
            fmt_poly_expr(left)?,
            fmt_poly_expr(right)?
        )),
        CertExpr::Mul { left, right } => Ok(format!(
            "PolyExpr.mul ({}) ({})",
            fmt_poly_expr(left)?,
            fmt_poly_expr(right)?
        )),
        CertExpr::Pow { base, exp } => Ok(format!("PolyExpr.pow ({}) {exp}", fmt_poly_expr(base)?)),
        _ => Err(CertError::UnsupportedOperator),
    }
}

/// Render a checked exact rational in the historical Lean model.
pub fn lean_rational(q: &crate::ExactRat) -> String {
    let literal = q.canonical();
    match literal.split_once('/') {
        Some((n, d)) => format!("r ({n}) {d}"),
        None => format!("RatQ.ofInt ({literal})"),
    }
}
