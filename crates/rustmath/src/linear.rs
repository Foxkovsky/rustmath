//! Solve explicit real affine systems and replay the mathematical claim.
//! Parameter names are the free coordinates in the original variable order.

use crate::{
    Budget, Error, Expr, Goal, Mode, Rational, Result, Session, Status, bind, latex, present, proof,
};
use math_algebra::{LinearSolution, LinearSystem};
use math_cert::linear::{self, Certificate, Report, Request, Witness};
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct LinearStatement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub goal: Goal,
    /// The order of columns in the matrix and coordinates in the answer.
    pub variables: Vec<String>,
    /// Expanded LaTeX, independent of any definitions in the session.
    pub left: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LinearSpace {
    Empty,
    /// Each direction varies one free coordinate over the reals. All
    /// entries are exact LaTeX numbers, indices are zero-based.
    Affine {
        origin: Vec<String>,
        directions: Vec<Vec<String>>,
        free_indices: Vec<usize>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct LinearConclusion {
    pub status: Status,
    pub complete: bool,
    pub domain: String,
    pub solutions: String,
    pub space: LinearSpace,
}

pub type CheckedLinear = proof::Replayed<LinearStatement, LinearConclusion, Certificate>;

impl CheckedLinear {
    /// Evaluate the checked parametrization at exact rational coordinates.
    /// For a point use an empty parameter list. Empty sets return `None`.
    pub fn point_at(
        &self,
        parameters: &[Rational],
        b: &mut Budget,
    ) -> Result<Option<Vec<Rational>>> {
        b.check()?;
        let Report::Affine { origin, directions } = &self.certificate().report else {
            return Ok(None);
        };
        if parameters.len() != directions.len() {
            return Err(Error::Invalid("expected one value per free coordinate"));
        }
        b.reserve(origin.len().saturating_mul(size_of::<Rational>()))?;
        let mut result = origin
            .iter()
            .map(|t| present::coefficient(t, b))
            .collect::<Result<Vec<_>>>()?;
        for (t, direction) in parameters.iter().zip(directions) {
            for (slot, c) in result.iter_mut().zip(direction) {
                *slot = slot.add(&present::coefficient(c, b)?.mul(t, b)?, b)?;
            }
        }
        Ok(Some(result))
    }
}

impl Session {
    /// Solve a nonempty equality system, or a matrix with the right-hand
    /// side as its final column. Give one free LaTeX name per unknown.
    pub fn solve_linear(
        &self,
        source: &str,
        variables: &[&str],
        b: &mut Budget,
    ) -> Result<CheckedLinear> {
        let expr = self.interpret(source, b)?;
        let request = self.linear_request(&expr, variables, false, b)?;
        let (report, witness) = propose(&expr, &request, b)?;
        let evidence = Certificate {
            version: linear::VERSION,
            request,
            report,
            witness,
        };
        replay(&evidence.request, &evidence, b)?;
        finish(&expr, evidence, b)
    }

    /// Check evidence for the given expanded LaTeX and ordered variables.
    /// This path neither evaluates session programs nor searches for pivots.
    pub fn verify_linear_certificate(
        &self,
        source: &str,
        variables: &[&str],
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedLinear> {
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let evidence = linear::decode(json)?;
        let expr = self.parse(source, b)?;
        let expected = self.linear_request(&expr, variables, true, b)?;
        replay(&expected, &evidence, b)?;
        finish(&expr, evidence, b)
    }

    fn linear_request(
        &self,
        expr: &Expr,
        variables: &[&str],
        replay: bool,
        b: &mut Budget,
    ) -> Result<Request> {
        if self.variable().is_some() || !self.context.assumptions().is_empty() {
            return Err(Error::Unsupported(
                "linear systems require explicit variables and no premises",
            ));
        }
        self.affine_request(expr, variables, replay, b)
    }

    pub(crate) fn affine_request(
        &self,
        expr: &Expr,
        variables: &[&str],
        replay: bool,
        b: &mut Budget,
    ) -> Result<Request> {
        Ok(Request {
            mode: bind::mode(self),
            variables: self.coordinate_names(variables, replay, b)?,
            input: bind::program(expr, b)?,
        })
    }

    pub(crate) fn coordinate_names(
        &self,
        variables: &[&str],
        replay: bool,
        b: &mut Budget,
    ) -> Result<Vec<String>> {
        if self.variable().is_some() {
            return Err(Error::Invalid("use only the explicit coordinate list"));
        }
        if variables.is_empty() {
            return Err(Error::Invalid("expected at least one variable"));
        }
        b.reserve(variables.len().saturating_mul(128))?;
        let mut seen = BTreeSet::new();
        let mut names = Vec::with_capacity(variables.len());
        for v in variables {
            let x = self.parse(v, b)?;
            let name = x
                .term(x.root())?
                .as_user()
                .ok_or(Error::Invalid("expected a single free symbol per column"))?;
            if !replay && self.context.binding(name).is_some() {
                return Err(Error::Invalid("a bound name cannot be a target variable"));
            }
            b.reserve(name.len().saturating_mul(2))?;
            if !seen.insert(name.to_string()) {
                return Err(Error::Invalid("duplicate variable"));
            }
            names.push(name.to_string());
        }
        Ok(names)
    }
}

pub(crate) fn propose(expr: &Expr, request: &Request, b: &mut Budget) -> Result<(Report, Witness)> {
    let names = request
        .variables
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>();
    let solution = LinearSystem::read(expr, &names, b)?.solve(b)?;
    encode(solution, b)
}

fn encode(solution: LinearSolution, b: &mut Budget) -> Result<(Report, Witness)> {
    fn rows(v: &[Vec<Rational>], b: &mut Budget) -> Result<Vec<Vec<String>>> {
        b.reserve(v.len().saturating_mul(size_of::<Vec<String>>()))?;
        v.iter().map(|row| bind::coefficients(row, b)).collect()
    }
    Ok(match solution {
        LinearSolution::Empty { contradiction } => (
            Report::Empty,
            Witness::Contradiction {
                weights: bind::coefficients(&contradiction, b)?,
            },
        ),
        LinearSolution::Affine {
            origin,
            directions,
            minor,
        } => (
            Report::Affine {
                origin: bind::coefficients(&origin, b)?,
                directions: rows(&directions, b)?,
            },
            Witness::PivotMinor {
                rows: minor.rows,
                columns: minor.columns,
                lu: rows(&minor.lu, b)?,
            },
        ),
    })
}

fn replay(expected: &Request, c: &Certificate, b: &mut Budget) -> Result<()> {
    let host = b.limits();
    proof::metered(b, |mut limits, charge| {
        // Dense dot products need a batch budget at larger ranks. Keep
        // the independent node, depth and integer-width ceilings.
        limits.operations = host.operations;
        limits.bytes = host.bytes;
        linear::verify_with(expected, c, limits, charge)
    })
}

fn finish(expr: &Expr, evidence: Certificate, b: &mut Budget) -> Result<CheckedLinear> {
    let request = &evidence.request;
    let variables = labels(request, b)?;
    let domain = if variables.len() == 1 {
        r"\mathbb{R}".into()
    } else {
        format!(r"\mathbb{{R}}^{{{}}}", variables.len())
    };
    let (space, solutions) = describe(&variables, &evidence.report, &evidence.witness, b)?;
    let statement = LinearStatement {
        mode: request.mode,
        goal: Goal::Solve,
        variables,
        left: latex(expr, b)?,
    };
    let conclusion = LinearConclusion {
        status: Status::Certified,
        complete: true,
        domain,
        solutions,
        space,
    };
    b.check()?;
    Ok(CheckedLinear::from_replay(statement, conclusion, evidence))
}

pub(crate) fn labels(request: &Request, b: &mut Budget) -> Result<Vec<String>> {
    request
        .variables
        .iter()
        .map(|s| Session::target_latex(s, b))
        .collect()
}

pub(crate) fn describe(
    variables: &[String],
    report: &Report,
    witness: &Witness,
    b: &mut Budget,
) -> Result<(LinearSpace, String)> {
    Ok(match (report, witness) {
        (Report::Empty, Witness::Contradiction { .. }) => {
            (LinearSpace::Empty, r"\varnothing".into())
        }
        (Report::Affine { origin, directions }, Witness::PivotMinor { columns, .. }) => {
            let free_indices = (0..variables.len())
                .filter(|i| columns.binary_search(i).is_err())
                .collect::<Vec<_>>();
            let origin = tex_vector(origin, b)?;
            let directions = directions
                .iter()
                .map(|d| tex_vector(d, b))
                .collect::<Result<Vec<_>>>()?;
            let text = equations(variables, &origin, &directions, &free_indices, b)?;
            (
                LinearSpace::Affine {
                    origin,
                    directions,
                    free_indices,
                },
                text,
            )
        }
        _ => return Err(Error::Invariant("unexpected checked solution space")),
    })
}

fn tex_vector(v: &[String], b: &mut Budget) -> Result<Vec<String>> {
    b.reserve(v.len().saturating_mul(size_of::<String>()))?;
    v.iter()
        .map(|x| {
            b.work(1)?;
            b.reserve(x.len() + 16)?;
            let t = present::rational(x);
            b.output(t.len())?;
            Ok(t)
        })
        .collect()
}

fn append(out: &mut String, text: &str, b: &mut Budget) -> Result<()> {
    b.output(text.len())?;
    b.reserve(text.len())?;
    out.push_str(text);
    Ok(())
}

fn equations(
    names: &[String],
    origin: &[String],
    directions: &[Vec<String>],
    free: &[usize],
    b: &mut Budget,
) -> Result<String> {
    let mut out = String::new();
    if names.len() > 1 {
        append(&mut out, r"\begin{cases}", b)?;
    }
    for (i, name) in names.iter().enumerate() {
        if i != 0 {
            append(&mut out, r"\\", b)?;
        }
        append(&mut out, name, b)?;
        if free.binary_search(&i).is_ok() {
            append(&mut out, r"\in\mathbb{R}", b)?;
            continue;
        }
        append(&mut out, "=", b)?;
        let mut written = origin[i] != "0";
        if written {
            append(&mut out, &origin[i], b)?;
        }
        for (&j, d) in free.iter().zip(directions) {
            b.work(1)?;
            if d[i] == "0" {
                continue;
            }
            let coeff = if let Some(c) = d[i].strip_prefix('-') {
                append(&mut out, "-", b)?;
                c
            } else {
                if written {
                    append(&mut out, "+", b)?;
                }
                &d[i]
            };
            if coeff != "1" {
                append(&mut out, coeff, b)?;
                append(&mut out, r"\cdot ", b)?;
            }
            append(&mut out, &names[j], b)?;
            written = true;
        }
        if !written {
            append(&mut out, "0", b)?;
        }
    }
    if names.len() > 1 {
        append(&mut out, r"\end{cases}", b)?;
    }
    Ok(out)
}
