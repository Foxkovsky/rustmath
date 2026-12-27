//! Lean 4 proof-certificate encoders for the remaining 7 structured model routes:
//! `LinearSystemQ`, `ComplexArithQ`, `GradPartialQ`, `ImplicitDerivQ`,
//! `NonlinearSystemQ`, `PolySignIntervalQ`, and `ParametricLinearQ`.

use crate::lean_export::{fmt_mat, fmt_poly, fmt_poly_expr, fmt_rat};
use crate::lean_export_ext::fmt_root_factors;
use crate::linear_q::extract_system_matrix;
use crate::rat::ExactRat;
use crate::schema::{
    CertBound, CertComplex, CertComplexExpr, CertExpr, CertInterval, CertRelOp, Conclusion, MvTerm,
    ParamDegenerateOutcome, ParamExceptionalBranch, Witness,
};
use crate::{Budget, CertError};

pub(crate) fn encode_model_route(
    problem: &CertExpr,
    targets: &[String],
    conclusion: &Conclusion,
    witness: &Witness,
    budget: &Budget,
) -> Result<Option<(&'static str, String)>, CertError> {
    if let Some(res) = encode_linear_complex_routes(problem, targets, conclusion, witness, budget)?
    {
        return Ok(Some(res));
    }
    if let Some(res) = encode_multivar_routes(problem, conclusion, witness) {
        return Ok(Some(res));
    }
    encode_ineq_param_routes(problem, targets, conclusion, witness)
}

fn encode_linear_complex_routes(
    problem: &CertExpr,
    targets: &[String],
    conclusion: &Conclusion,
    witness: &Witness,
    budget: &Budget,
) -> Result<Option<(&'static str, String)>, CertError> {
    match (problem, conclusion, witness) {
        (
            CertExpr::System { equations },
            Conclusion::LinearSolution { values },
            Witness::LinearSystemQ { inverse },
        ) => {
            let (mat_a, vec_b) = extract_system_matrix(equations, targets, budget)?;
            Ok(Some((
                "LinearSystemCert",
                format!(
                    "checkLinearSystem {} {} {} {}",
                    fmt_exact_mat(&mat_a),
                    fmt_exact_vec(&vec_b),
                    fmt_poly(values),
                    fmt_mat(inverse)
                ),
            )))
        }
        (
            CertExpr::ComplexArith { expr },
            Conclusion::ComplexValue { value },
            Witness::ComplexArithQ { .. },
        ) => Ok(Some((
            "ComplexArithCert",
            format!(
                "checkComplexArith ({}) ({})",
                fmt_complex_expr(expr),
                fmt_complex(value)
            ),
        ))),
        _ => Ok(None),
    }
}

fn encode_multivar_routes(
    problem: &CertExpr,
    conclusion: &Conclusion,
    witness: &Witness,
) -> Option<(&'static str, String)> {
    match (problem, conclusion, witness) {
        (
            CertExpr::MultivarPoly { arity, terms },
            Conclusion::GradientPolys { partials },
            Witness::GradPartialQ { .. },
        ) => Some((
            "MultivarDerivCert",
            format!(
                "checkGradient {arity} {} {}",
                fmt_mv_poly(terms),
                fmt_mv_poly_list(partials)
            ),
        )),
        (
            CertExpr::ImplicitCurve { terms, x0, y0 },
            Conclusion::ImplicitSlope { slope },
            Witness::ImplicitDerivQ { .. },
        ) => Some((
            "ImplicitDerivCert",
            format!(
                "checkImplicitDeriv {} ({}) ({}) ({})",
                fmt_mv_poly(terms),
                fmt_rat(x0),
                fmt_rat(y0),
                fmt_rat(slope)
            ),
        )),
        (
            CertExpr::NonlinearPolySystem { arity, equations },
            Conclusion::NonlinearTuples { tuples },
            Witness::NonlinearSystemQ { .. },
        ) => Some((
            "NonlinearSystemCert",
            format!(
                "checkNonlinearSystem {arity} {} {}",
                fmt_mv_poly_list(equations),
                fmt_mat(tuples)
            ),
        )),
        _ => None,
    }
}

fn encode_ineq_param_routes(
    problem: &CertExpr,
    targets: &[String],
    conclusion: &Conclusion,
    witness: &Witness,
) -> Result<Option<(&'static str, String)>, CertError> {
    match (problem, conclusion, witness) {
        (
            CertExpr::Ineq { rel, lhs, rhs },
            Conclusion::IntervalSet { intervals },
            Witness::PolySignIntervalQ { leading, factors },
        ) => Ok(Some((
            "PolyIneqCert",
            format!(
                "checkPolyIneq {} ({}) ({}) ({}) {} {}",
                fmt_rel_op(*rel),
                fmt_poly_expr(lhs)?,
                fmt_poly_expr(rhs)?,
                fmt_rat(leading),
                fmt_root_factors(factors),
                fmt_intervals(intervals)
            ),
        ))),
        (
            CertExpr::Eq { lhs, rhs },
            Conclusion::ParametricLinear {
                param,
                generic_root,
                exceptional,
            },
            Witness::ParametricLinearQ {
                a_leading,
                a_factors,
                d_cofactor,
            },
        ) => {
            let target_x = targets
                .first()
                .ok_or(CertError::InvalidTargetArity)?
                .as_str();
            let (gen_num, gen_den) = split_generic_fraction(generic_root);
            Ok(Some((
                "ParametricLinearCert",
                format!(
                    "checkParametricLinear ({}) ({}) ({}) ({}) {} ({}) {} {}",
                    fmt_bivar_expr(lhs, target_x, param)?,
                    fmt_bivar_expr(rhs, target_x, param)?,
                    fmt_poly_expr(gen_num)?,
                    fmt_poly_expr(gen_den)?,
                    fmt_exceptional(exceptional),
                    fmt_rat(a_leading),
                    fmt_root_factors(a_factors),
                    fmt_poly(d_cofactor)
                ),
            )))
        }
        _ => Ok(None),
    }
}

fn split_generic_fraction(expr: &CertExpr) -> (&CertExpr, &CertExpr) {
    static ONE_LIT: CertExpr = CertExpr::Rat {
        value: crate::rat::CertRat::from_int(1),
    };
    match expr {
        CertExpr::Div { num, den } => (num.as_ref(), den.as_ref()),
        other => (other, &ONE_LIT),
    }
}

fn fmt_exact_vec(items: &[ExactRat]) -> String {
    let parts: Vec<String> = items
        .iter()
        .map(crate::lean_export::lean_rational)
        .collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_exact_mat(rows: &[Vec<ExactRat>]) -> String {
    let parts: Vec<String> = rows.iter().map(|r| fmt_exact_vec(r)).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_complex(z: &CertComplex) -> String {
    format!("⟨{}, {}⟩", fmt_rat(&z.re), fmt_rat(&z.im))
}

fn fmt_complex_expr(expr: &CertComplexExpr) -> String {
    match expr {
        CertComplexExpr::Const { value } => format!("ComplexExpr.const ({})", fmt_complex(value)),
        CertComplexExpr::Add { left, right } => format!(
            "ComplexExpr.add ({}) ({})",
            fmt_complex_expr(left),
            fmt_complex_expr(right)
        ),
        CertComplexExpr::Sub { left, right } => format!(
            "ComplexExpr.sub ({}) ({})",
            fmt_complex_expr(left),
            fmt_complex_expr(right)
        ),
        CertComplexExpr::Mul { left, right } => format!(
            "ComplexExpr.mul ({}) ({})",
            fmt_complex_expr(left),
            fmt_complex_expr(right)
        ),
        CertComplexExpr::Neg { inner } => format!("ComplexExpr.neg ({})", fmt_complex_expr(inner)),
        CertComplexExpr::Conj { inner } => {
            format!("ComplexExpr.conj ({})", fmt_complex_expr(inner))
        }
        CertComplexExpr::Div { num, den } => format!(
            "ComplexExpr.div ({}) ({})",
            fmt_complex_expr(num),
            fmt_complex_expr(den)
        ),
        CertComplexExpr::Pow { base, exp } => {
            format!("ComplexExpr.pow ({}) {exp}", fmt_complex_expr(base))
        }
    }
}

fn fmt_mv_poly(terms: &[MvTerm]) -> String {
    let parts: Vec<String> = terms
        .iter()
        .map(|t| {
            let exps: Vec<String> = t.exps.iter().map(ToString::to_string).collect();
            format!("⟨{}, [{}]⟩", fmt_rat(&t.coeff), exps.join(", "))
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_mv_poly_list(polys: &[Vec<MvTerm>]) -> String {
    let parts: Vec<String> = polys.iter().map(|p| fmt_mv_poly(p)).collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_rel_op(rel: CertRelOp) -> &'static str {
    match rel {
        CertRelOp::Lt => ".lt",
        CertRelOp::Le => ".le",
        CertRelOp::Gt => ".gt",
        CertRelOp::Ge => ".ge",
    }
}

fn fmt_bound(b: &CertBound) -> String {
    let cl = if b.closed { "true" } else { "false" };
    match &b.value {
        None => format!("⟨none, {cl}⟩"),
        Some(v) => format!("⟨some ({}), {cl}⟩", fmt_rat(v)),
    }
}

fn fmt_intervals(intervals: &[CertInterval]) -> String {
    let parts: Vec<String> = intervals
        .iter()
        .map(|iv| format!("⟨{}, {}⟩", fmt_bound(&iv.lower), fmt_bound(&iv.upper)))
        .collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_exceptional(branches: &[ParamExceptionalBranch]) -> String {
    let parts: Vec<String> = branches
        .iter()
        .map(|b| {
            let out = match b.outcome {
                ParamDegenerateOutcome::AllBaseSet => ".allBaseSet",
                ParamDegenerateOutcome::NoSolution => ".noSolution",
            };
            format!("⟨{}, {out}⟩", fmt_rat(&b.param_value))
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

fn fmt_bivar_expr(expr: &CertExpr, var_x: &str, param: &str) -> Result<String, CertError> {
    match expr {
        CertExpr::Rat { value } => Ok(format!("BivarExpr.const ({})", fmt_rat(value))),
        CertExpr::Var { name } if name == var_x => Ok("BivarExpr.varX".to_owned()),
        CertExpr::Var { name } if name == param => Ok("BivarExpr.param".to_owned()),
        CertExpr::Add { left, right } => Ok(format!(
            "BivarExpr.add ({}) ({})",
            fmt_bivar_expr(left, var_x, param)?,
            fmt_bivar_expr(right, var_x, param)?
        )),
        CertExpr::Sub { left, right } => Ok(format!(
            "BivarExpr.sub ({}) ({})",
            fmt_bivar_expr(left, var_x, param)?,
            fmt_bivar_expr(right, var_x, param)?
        )),
        CertExpr::Mul { left, right } => Ok(format!(
            "BivarExpr.mul ({}) ({})",
            fmt_bivar_expr(left, var_x, param)?,
            fmt_bivar_expr(right, var_x, param)?
        )),
        CertExpr::Pow { base, exp } => Ok(format!(
            "BivarExpr.pow ({}) {exp}",
            fmt_bivar_expr(base, var_x, param)?
        )),
        _ => Err(CertError::UnsupportedOperator),
    }
}
