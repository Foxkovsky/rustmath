//! Extended Lean 4 proof-certificate encoders for algebra, calculus, combinatorics,
//! number theory, trigonometry, ODE systems, area splits, and matrix row operations.

use crate::CertError;
use crate::lean_export::{fmt_mat, fmt_poly, fmt_poly_expr, fmt_rat};
use crate::schema::{
    CertExpr, CombOp, Conclusion, ConicCoeffs, ConicFamily, RootFactor, RowOpSpec, TrigCircleOp,
    Witness,
};

pub(crate) fn encode_extended_route(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Result<Option<(&'static str, String)>, CertError> {
    if let Some(res) = encode_poly_calc_routes(problem, conclusion, witness)? {
        return Ok(Some(res));
    }
    if let Some(res) = encode_discrete_routes(problem, conclusion, witness) {
        return Ok(Some(res));
    }
    if let Some(res) = encode_conic_trig_routes(problem, conclusion, witness) {
        return Ok(Some(res));
    }
    Ok(encode_ode_area_row_routes(problem, conclusion, witness))
}

fn encode_poly_calc_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Result<Option<(&'static str, String)>, CertError> {
    match (problem, conclusion, witness) {
        (
            CertExpr::Eq { lhs, rhs },
            Conclusion::RootSet { roots },
            Witness::PolyRootSetQ { leading, factors },
        ) => Ok(Some((
            "PolyRootCert",
            format!(
                "checkPolyRootSet ({}) ({}) ({}) {} {}",
                fmt_poly_expr(lhs)?,
                fmt_poly_expr(rhs)?,
                fmt_rat(leading),
                fmt_root_factors(factors),
                fmt_poly(roots)
            ),
        ))),
        (
            _,
            Conclusion::Identity {
                lhs: CertExpr::Div { num, den },
                rhs,
            },
            Witness::RationalCancelQ {
                denom_coeffs: d,
                quotient_coeffs: q,
            },
        ) => Ok(Some((
            "RationalCancelCert",
            format!(
                "checkRationalCancel ({}) ({}) ({}) {} {}",
                fmt_poly_expr(num)?,
                fmt_poly_expr(den)?,
                fmt_poly_expr(rhs)?,
                fmt_poly(d),
                fmt_poly(q)
            ),
        ))),
        (
            CertExpr::Div { num, den },
            Conclusion::PolyDivision {
                quotient,
                remainder,
            },
            Witness::PolyDivQ {
                divisor_coeffs: d,
                quotient_coeffs: q,
                remainder_coeffs: rem,
            },
        ) => encode_poly_div(num, den, quotient, remainder, d, q, rem),
        _ => encode_deriv_integral_routes(problem, conclusion, witness),
    }
}

fn encode_poly_div(
    num: &CertExpr,
    den: &CertExpr,
    quotient: &CertExpr,
    remainder: &CertExpr,
    d: &[crate::CertRat],
    q: &[crate::CertRat],
    rem: &[crate::CertRat],
) -> Result<Option<(&'static str, String)>, CertError> {
    Ok(Some((
        "PolyDivCert",
        format!(
            "checkPolyDiv ({}) ({}) ({}) ({}) {} {} {}",
            fmt_poly_expr(num)?,
            fmt_poly_expr(den)?,
            fmt_poly_expr(quotient)?,
            fmt_poly_expr(remainder)?,
            fmt_poly(d),
            fmt_poly(q),
            fmt_poly(rem)
        ),
    )))
}

fn encode_deriv_integral_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Result<Option<(&'static str, String)>, CertError> {
    match (problem, conclusion, witness) {
        (
            expr,
            Conclusion::PolyDerivative { order, derivative },
            Witness::PolyDerivQ {
                input_coeffs,
                deriv_coeffs,
            },
        ) => Ok(Some((
            "PolyDerivCert",
            format!(
                "checkPolyDeriv {order} ({}) ({}) {} {}",
                fmt_poly_expr(expr)?,
                fmt_poly_expr(derivative)?,
                fmt_poly(input_coeffs),
                fmt_poly(deriv_coeffs)
            ),
        ))),
        (
            expr,
            Conclusion::PolyAntiderivative { antiderivative },
            Witness::PolyIntegralQ {
                integrand_coeffs,
                antideriv_coeffs,
            },
        ) => Ok(Some((
            "PolyIntegralCert",
            format!(
                "checkPolyAntideriv ({}) ({}) {} {}",
                fmt_poly_expr(expr)?,
                fmt_poly_expr(antiderivative)?,
                fmt_poly(integrand_coeffs),
                fmt_poly(antideriv_coeffs)
            ),
        ))),
        (
            expr,
            Conclusion::PolyDefiniteIntegral {
                lower,
                upper,
                value,
            },
            Witness::PolyIntegralQ {
                integrand_coeffs,
                antideriv_coeffs,
            },
        ) => Ok(Some((
            "PolyIntegralCert",
            format!(
                "checkPolyDefinite ({}) ({}) ({}) ({}) {} {}",
                fmt_poly_expr(expr)?,
                fmt_rat(lower),
                fmt_rat(upper),
                fmt_rat(value),
                fmt_poly(integrand_coeffs),
                fmt_poly(antideriv_coeffs)
            ),
        ))),
        _ => Ok(None),
    }
}

fn encode_discrete_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::Combinatorics { comb_op, n, k },
            Conclusion::CombValue { decimal },
            Witness::CombinatoricsQ { .. },
        ) => Some((
            "CombinatoricsCert",
            format!("checkComb {} {n} {k} {decimal}", fmt_comb_op(*comb_op)),
        )),
        (
            CertExpr::GcdPair { a, b },
            Conclusion::GcdValue { gcd },
            Witness::NumberTheoryQ {
                bezout_u, bezout_v, ..
            },
        ) => Some((
            "ModularArithCert",
            format!("checkBezoutGcd {a} {b} {gcd} ({bezout_u}) ({bezout_v})"),
        )),
        (
            CertExpr::LcmPair { a, b },
            Conclusion::LcmValue { lcm },
            Witness::NumberTheoryQ {
                gcd,
                bezout_u,
                bezout_v,
            },
        ) => Some((
            "ModularArithCert",
            format!("checkLcmViaBezout {a} {b} {gcd} {lcm} ({bezout_u}) ({bezout_v})"),
        )),
        (
            CertExpr::ModInverse { a, modulus },
            Conclusion::ModInverseValue { inverse },
            Witness::NumberTheoryQ { .. },
        ) => Some((
            "ModularArithCert",
            format!("checkModInverse {a} {modulus} {inverse}"),
        )),
        _ => None,
    }
}

fn encode_conic_trig_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::Conic { coeffs },
            Conclusion::ConicClass { family, center },
            Witness::ConicCheckQ { .. },
        ) => {
            let fam = format!(
                "checkConicFamily ({}) {}",
                fmt_conic(coeffs),
                fmt_conic_family(*family)
            );
            let expr = match center {
                None => fam,
                Some((h, k)) => format!(
                    "({fam} && checkConicCenter ({}) ({}) ({}))",
                    fmt_conic(coeffs),
                    fmt_rat(h),
                    fmt_rat(k)
                ),
            };
            Some(("ConicSectionCert", expr))
        }
        (
            CertExpr::TrigCircle {
                op_kind,
                first: (c1, s1),
                second,
            },
            Conclusion::TrigCirclePair { cos_val, sin_val },
            Witness::TrigCircleQ { .. },
        ) => match (op_kind, second) {
            (TrigCircleOp::DoubleAngle, None) => Some((
                "TrigCircleCert",
                format!(
                    "checkTrigDouble ({}) ({}) ({}) ({})",
                    fmt_rat(c1),
                    fmt_rat(s1),
                    fmt_rat(cos_val),
                    fmt_rat(sin_val)
                ),
            )),
            (TrigCircleOp::AngleAdd, Some((c2, s2))) => Some((
                "TrigCircleCert",
                format!(
                    "checkTrigAdd ({}) ({}) ({}) ({}) ({}) ({})",
                    fmt_rat(c1),
                    fmt_rat(s1),
                    fmt_rat(c2),
                    fmt_rat(s2),
                    fmt_rat(cos_val),
                    fmt_rat(sin_val)
                ),
            )),
            _ => None,
        },
        _ => None,
    }
}

fn encode_ode_area_row_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::OdeSystemConst { matrix, forcing },
            Conclusion::OdeSystemPolySolution { solution_polys },
            Witness::OdeSystemQ { .. },
        ) => Some((
            "OdeSystemCert",
            format!(
                "checkOdeSystem {} {} {} {}",
                matrix.len(),
                fmt_mat(matrix),
                fmt_mat(forcing),
                fmt_mat(solution_polys)
            ),
        )),
        (
            CertExpr::PolyArea { poly, .. },
            Conclusion::PolyAreaValue { area },
            Witness::PolyAreaSplitQ {
                antideriv,
                nodes,
                signs,
            },
        ) => Some((
            "AreaSplitCert",
            format!(
                "checkPolyAreaSplit {} {} {} {} ({})",
                fmt_poly(poly),
                fmt_poly(antideriv),
                fmt_poly(nodes),
                fmt_bools(signs),
                fmt_rat(area)
            ),
        )),
        (
            CertExpr::MatrixRowOp { before, op_spec },
            Conclusion::MatrixRowTransformed { after },
            Witness::MatrixRowStepQ { .. },
        ) => Some((
            "MatrixRowStepCert",
            format!(
                "checkMatrixRowStep {} {} ({}) {} {}",
                before.len(),
                before.first().map_or(0, Vec::len),
                fmt_row_op(op_spec),
                fmt_mat(before),
                fmt_mat(after)
            ),
        )),
        _ => None,
    }
}

pub(crate) fn fmt_row_op(op: &RowOpSpec) -> String {
    match op {
        RowOpSpec::Swap { r1, r2 } => format!("RowOp.swap {r1} {r2}"),
        RowOpSpec::Scale { row, factor } => format!("RowOp.scale {row} ({})", fmt_rat(factor)),
        RowOpSpec::AddMul { src, dst, factor } => {
            format!("RowOp.addMul {src} {dst} ({})", fmt_rat(factor))
        }
    }
}

pub(crate) fn fmt_root_factors(factors: &[RootFactor]) -> String {
    let items: Vec<String> = factors
        .iter()
        .map(|f| format!("⟨{}, {}⟩", fmt_rat(&f.root), f.multiplicity))
        .collect();
    format!("[{}]", items.join(", "))
}

fn fmt_comb_op(op: CombOp) -> &'static str {
    match op {
        CombOp::Factorial => ".factorial",
        CombOp::Choose => ".choose",
        CombOp::Perm => ".perm",
    }
}

fn fmt_conic_family(family: ConicFamily) -> &'static str {
    match family {
        ConicFamily::EllipseOrCircle => ".ellipseOrCircle",
        ConicFamily::Parabola => ".parabola",
        ConicFamily::Hyperbola => ".hyperbola",
    }
}

fn fmt_conic(q: &ConicCoeffs) -> String {
    format!(
        "⟨{}, {}, {}, {}, {}, {}⟩",
        fmt_rat(&q.a),
        fmt_rat(&q.b),
        fmt_rat(&q.c),
        fmt_rat(&q.d),
        fmt_rat(&q.e),
        fmt_rat(&q.f)
    )
}

fn fmt_bools(items: &[bool]) -> String {
    let parts: Vec<&str> = items
        .iter()
        .map(|b| if *b { "true" } else { "false" })
        .collect();
    format!("[{}]", parts.join(", "))
}
